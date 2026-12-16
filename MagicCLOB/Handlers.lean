/-
  MagicCLOB.Handlers
  One handler per instruction (see `MagicCLOB.Entrypoint` for the instruction table). Each is
  `@[noinline]` and exported, so a program can route them itself instead of using `dispatch`.

  Access rules: the market authority alone credits ledger balances (`handleRegisterDeposit`).
  Delegate, commit and commit+undelegate accept any signing payer, like ephemeral-rollups-sdk.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import MagicSVM.Seeds
import MagicSVM.System
import MagicSVM.Delegate
import MagicSVM.Intent
import MagicCLOB.Engine

open LeanSVM
open LeanSVM.CPI

namespace MagicSVM.Clob

variable [ClobConfig]

/-- `op = 0`: create the market PDA `[tag, payer]` (payer becomes the authority).
    Accounts `[payer(W,S), market(W), system_program]`, data `[0, bump u8]` (the canonical bump). -/
@[noinline] def handleInitMarket (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let payer   := a0
  let market  ← AccountView.nextCursor payer
  let sysProg ← AccountView.nextCursor market
  AccountView.requireNonDup payer
  AccountView.requireNonDup market
  AccountView.requireNonDup sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require ((← AccountView.dataLen market) == 0) Err.accountAlreadyInitialized

  -- 4 tag + 1 canonical bump (+3), 32 outPda, 96 seed group
  let buf ← stackAlloc 136
  let outPda := buf + 8
  let seeds  := buf + 40
  storeU32 buf 0 TAG
  let _ ← Seeds.write2 seeds buf 4 (AccountView.keyPtr payer) 32
  SolanaM.require ((← tryFindProgramAddress seeds 2 progId outPda (buf + 4)) == 0) Err.invalidSeeds
  let canonBump ← loadU8 buf 4
  SolanaM.require ((← loadU8 ixPtr 1) == canonBump) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr market)) Err.invalidSeeds
  -- Tolerates lamports pre-funded at the market address.
  createPdaWithSigners sysProg payer market marketSize progId (← Seeds.addBump seeds (buf + 4) 2)

  AccountView.writeDataU8  market offInit 1
  AccountView.writeDataU8  market offBump canonBump
  pubkeyCopy (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr payer)
  AccountView.writeDataU64 market offNextOrderId 1
  AccountView.writeDataU64 market offSeq 1

/-- `op = 1`: register `trader` (if new) and credit its free balances. Authority only (ledger
    balances are not backed by tokens in this version). `trader` may be the authority itself.
    Accounts `[authority(S), market(W), trader]`, data `[1, base u64, quote u64]`. -/
@[noinline] def handleRegisterDeposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let auth      := a0
  let market    ← AccountView.nextCursor auth
  let rawTrader ← AccountView.nextCursor market
  AccountView.requireNonDup auth
  AccountView.requireNonDup market
  let trader ← AccountView.resolveDup rawTrader 0 auth
  SolanaM.require (← AccountView.isSigner auth) Err.missingRequiredSignature
  checkMarket market progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr auth))
    Err.missingRequiredSignature

  let baseAmt  ← loadU64 ixPtr 1
  let quoteAmt ← loadU64 ixPtr 9
  let numTraders ← AccountView.readDataU64 market offNumTraders
  SolanaM.require (numTraders <= MAX_TRADERS) Err.invalidAccountData
  let existing ← findTraderLoop market (AccountView.keyPtr trader) 0 numTraders
  let slot ←
    if existing < MAX_TRADERS then
      pure existing
    else
      SolanaM.require (numTraders < MAX_TRADERS) Err.accountDataTooSmall
      pubkeyCopy (traderPtr market numTraders) (AccountView.keyPtr trader)
      AccountView.writeDataU64 market offNumTraders (numTraders + 1)
      pure numTraders

  let tp := traderPtr market slot
  let newBase  ← checkedAdd64 (← loadU64 tp trOffBaseFree) baseAmt
  let newQuote ← checkedAdd64 (← loadU64 tp trOffQuoteFree) quoteAmt
  storeU64 tp trOffBaseFree  newBase
  storeU64 tp trOffQuoteFree newQuote
  AccountView.writeDataU64 market offSeq (← checkedAdd64 (← AccountView.readDataU64 market offSeq) 1)

/-- `op = 2`: place a limit order. Locks worst-case collateral, matches crossing orders in
    price-time priority (cancel-maker STP), then rests the remainder if a slot is free and the
    trader is under `MAX_ORDERS_PER_TRADER`. Otherwise a partly filled order refunds the
    remainder and a fully unfilled one is rejected (`AccountDataTooSmall`).
    Accounts `[trader(S), market(W)]`, data `[2, side u8 (0 bid, 1 ask), price u64, qty u64]`. -/
@[noinline] def processPlaceOrder (trader market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 18) Err.invalidInstructionData
  AccountView.requireNonDup trader
  AccountView.requireNonDup market
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  checkMarket market progId

  let side  ← loadU8  ixPtr 1
  let price ← loadU64 ixPtr 2
  let qty   ← loadU64 ixPtr 10
  SolanaM.require (side <= 1) Err.invalidArgument
  SolanaM.require (price > 0 && qty > 0) Err.invalidArgument
  let notional ← checkedMul64 price qty

  let numTraders ← AccountView.readDataU64 market offNumTraders
  SolanaM.require (numTraders <= MAX_TRADERS) Err.invalidAccountData
  let takerIdx ← findTraderLoop market (AccountView.keyPtr trader) 0 numTraders
  SolanaM.require (takerIdx < MAX_TRADERS) Err.uninitializedAccount

  let tp := traderPtr market takerIdx
  if side == SIDE_BID then
    let qFree' ← checkedSub64 (← loadU64 tp trOffQuoteFree) notional Err.insufficientFunds
    let qLock' ← checkedAdd64 (← loadU64 tp trOffQuoteLocked) notional
    storeU64 tp trOffQuoteFree   qFree'
    storeU64 tp trOffQuoteLocked qLock'
  else
    let bFree' ← checkedSub64 (← loadU64 tp trOffBaseFree) qty Err.insufficientFunds
    let bLock' ← checkedAdd64 (← loadU64 tp trOffBaseLocked) qty
    storeU64 tp trOffBaseFree   bFree'
    storeU64 tp trOffBaseLocked bLock'

  let remQty ← matchLoop market side takerIdx price qty MAX_ORDERS
  if remQty > 0 then
    let freeSlot ← findFreeOrderSlot market 0
    let traderOrders ← countTraderOrders market takerIdx 0 0
    if freeSlot < MAX_ORDERS && traderOrders < MAX_ORDERS_PER_TRADER then
      let oid ← AccountView.readDataU64 market offNextOrderId
      let oid' ← checkedAdd64 oid 1
      let op := orderPtr market freeSlot
      storeU8  op ordOffActive    1
      storeU8  op ordOffSide      side
      -- `takerIdx < numTraders ≤ MAX_TRADERS ≤ 255` (`ClobConfig.wf`), so this is lossless.
      storeU8  op ordOffTraderIdx takerIdx.toUInt8
      storeU64 op ordOffOrderId   oid
      storeU64 op ordOffPrice     price
      storeU64 op ordOffRemaining remQty
      storeU64 op ordOffOrigQty   qty
      AccountView.writeDataU64 market offNextOrderId oid'
    else
      SolanaM.require (remQty < qty) Err.accountDataTooSmall
      releaseLocked market takerIdx side price remQty

  AccountView.writeDataU64 market offSeq (← checkedAdd64 (← AccountView.readDataU64 market offSeq) 1)

/-- `op = 3`: cancel one of `trader`'s resting orders and unlock its remaining collateral.
    Accounts `[trader(S), market(W)]`, data `[3, order_id u64]`. -/
@[noinline] def processCancelOrder (trader market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  AccountView.requireNonDup trader
  AccountView.requireNonDup market
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  checkMarket market progId

  let orderId ← loadU64 ixPtr 1
  let numTraders ← AccountView.readDataU64 market offNumTraders
  SolanaM.require (numTraders <= MAX_TRADERS) Err.invalidAccountData
  let traderIdx ← findTraderLoop market (AccountView.keyPtr trader) 0 numTraders
  SolanaM.require (traderIdx < MAX_TRADERS) Err.uninitializedAccount
  let slot ← findOrderById market orderId 0
  SolanaM.require (slot < MAX_ORDERS) Err.invalidArgument
  let ownerIdx := (← loadU8 (orderPtr market slot) ordOffTraderIdx).toUInt64
  SolanaM.require (ownerIdx == traderIdx) Err.missingRequiredSignature

  cancelMakerSlot market slot
  AccountView.writeDataU64 market offSeq (← checkedAdd64 (← AccountView.readDataU64 market offSeq) 1)

/-- `op = 4` (base layer): delegate the market to the delegation program with seeds
    `[tag, authority]`, no periodic commits. Any signing payer may delegate.
    Accounts `[payer(W,S), market(W), owner_program, buffer(W), delegation_record(W),
    delegation_metadata(W), system_program, delegation_program]`,
    data `[4, has_validator u8, validator 32 bytes if has_validator ≠ 0]`. -/
@[noinline] def handleDelegate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let a ← DelegateAccounts.parse a0
  AccountView.requireNonDup a.pda
  checkMarket a.pda progId
  let valPtr : Ptr ←
    if (← loadU8 ixPtr 1) == 0 then pure 0
    else
      SolanaM.require (ixLen >= 34) Err.invalidInstructionData
      pure (ixPtr + 2)
  -- Delegation zeroes the market data: copy the seeds (tag @0, authority @8) to the stack first.
  let seeds ← stackAlloc 40
  storeU32 seeds 0 TAG
  pubkeyCopy (seeds + 8) (AccountView.dataPtr a.pda + offAuthority)
  let bump ← AccountView.readDataU8 a.pda offBump
  delegate2 a progId seeds 4 (seeds + 8) 32 bump marketSize 0xFFFFFFFF valPtr

/-- `op = 5` / `op = 6` (ER): commit, or commit and undelegate, the market. Any signing payer.
    Accounts `[payer(W,S), market(W), magic_program, magic_context(W)]`, data `[5]` / `[6]`. -/
@[noinline] def processCommit (payer market magicProg magicCtx : AccountView) (progId : Ptr)
    (undelegate : Bool) : SolanaM Unit := do
  AccountView.requireNonDup market
  checkMarket market progId
  if undelegate then commitAndUndelegate1 payer market magicProg magicCtx
  else commit1 payer market magicProg magicCtx

@[inline] def handleCommit (a0 : AccountView) (progId : Ptr) (undelegate : Bool) : SolanaM Unit := do
  let market    ← AccountView.nextCursor a0
  let magicProg ← AccountView.nextCursor market
  let magicCtx  ← AccountView.nextCursor magicProg
  processCommit a0 market magicProg magicCtx progId undelegate

end MagicSVM.Clob
