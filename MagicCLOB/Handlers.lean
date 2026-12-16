/-
  MagicCLOB.Handlers
  One handler per instruction (see `MagicCLOB.Entrypoint` for the instruction table). Each is
  `@[noinline]` and exported, so a program can route them itself instead of using `dispatch`.

  Access rules: ledger balances move only with real tokens. A trader credits itself with a signed
  `Deposit` into the market's vault and debits itself with `Withdraw` (vault-signed transfer
  out); both run on the base layer only. Delegate, commit and commit+undelegate accept any
  signing payer, like ephemeral-rollups-sdk.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import MagicSVM.Seeds
import MagicSVM.System
import MagicSVM.Delegate
import MagicSVM.Intent
import MagicSVM.Token
import MagicCLOB.Engine

open LeanSVM
open LeanSVM.CPI

namespace MagicSVM.Clob

variable [ClobConfig]

/-- `op = 0`: create the market PDA `[tag, payer]` (payer becomes the authority) over two
    pre-created vaults. Each vault must be a classic SPL token account of its mint owned by the
    vault authority PDA `[VAULT_TAG, market]`, with no delegate and no close authority; the mints
    must be distinct, initialized classic SPL Token mints. Stores mints, vault keys, decimals and
    the canonical vault authority bump in the header.
    Accounts `[payer(W,S), market(W), system_program, base_mint, quote_mint, base_vault,
    quote_vault]`, data `[0, bump u8]` (the canonical market bump). -/
@[noinline] def handleInitMarket (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let payer      := a0
  let market     ← AccountView.nextCursor payer
  let sysProg    ← AccountView.nextCursor market
  let baseMint   ← AccountView.nextCursor sysProg
  let quoteMint  ← AccountView.nextCursor baseMint
  let baseVault  ← AccountView.nextCursor quoteMint
  let quoteVault ← AccountView.nextCursor baseVault
  -- Non-duplicate entries are distinct keys: in particular base vault ≠ quote vault.
  AccountView.requireNonDup payer
  AccountView.requireNonDup market
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup baseMint
  AccountView.requireNonDup quoteMint
  AccountView.requireNonDup baseVault
  AccountView.requireNonDup quoteVault
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require ((← AccountView.dataLen market) == 0) Err.accountAlreadyInitialized

  -- 4 tag + market bump @4 + vault bump @5 (+2), 32 outPda, 96 seed group,
  -- 4 vault tag (+4), 32 vault seeds, 32 vault authority
  let buf ← stackAlloc 208
  let outPda    := buf + 8
  let seeds     := buf + 40
  let vaultTag  := buf + 136
  let vaultSeed := buf + 144
  let vaultAuth := buf + 176
  storeU32 buf 0 TAG
  let _ ← Seeds.write2 seeds buf 4 (AccountView.keyPtr payer) 32
  SolanaM.require ((← tryFindProgramAddress seeds 2 progId outPda (buf + 4)) == 0) Err.invalidSeeds
  let canonBump ← loadU8 buf 4
  SolanaM.require ((← loadU8 ixPtr 1) == canonBump) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr market)) Err.invalidSeeds

  storeU32 vaultTag 0 VAULT_TAG
  let _ ← Seeds.write2 vaultSeed vaultTag 4 (AccountView.keyPtr market) 32
  SolanaM.require ((← tryFindProgramAddress vaultSeed 2 progId vaultAuth (buf + 5)) == 0) Err.invalidSeeds
  let vaultBump ← loadU8 buf 5
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr baseMint) (AccountView.keyPtr quoteMint))) Err.invalidArgument
  let baseDecimals  ← Token.requireMint baseMint
  let quoteDecimals ← Token.requireMint quoteMint
  Token.requireTokenAccount baseVault (AccountView.keyPtr baseMint) vaultAuth
  Token.requireTokenAccount quoteVault (AccountView.keyPtr quoteMint) vaultAuth

  -- Tolerates lamports pre-funded at the market address.
  createPdaWithSigners sysProg payer market marketSize progId (← Seeds.addBump seeds (buf + 4) 2)

  let hdr := AccountView.dataPtr market
  AccountView.writeDataU8  market offInit 1
  AccountView.writeDataU8  market offBump canonBump
  AccountView.writeDataU8  market offVaultBump vaultBump
  AccountView.writeDataU8  market offBaseDecimals baseDecimals
  AccountView.writeDataU8  market offQuoteDecimals quoteDecimals
  pubkeyCopy (hdr + offAuthority) (AccountView.keyPtr payer)
  pubkeyCopy (hdr + offBaseMint) (AccountView.keyPtr baseMint)
  pubkeyCopy (hdr + offQuoteMint) (AccountView.keyPtr quoteMint)
  pubkeyCopy (hdr + offBaseVault) (AccountView.keyPtr baseVault)
  pubkeyCopy (hdr + offQuoteVault) (AccountView.keyPtr quoteVault)
  AccountView.writeDataU64 market offNextOrderId 1
  AccountView.writeDataU64 market offSeq 1

/-- Checks shared by deposit and withdraw, after which the vault, mint and token program are the
    market's for `asset`: `ixLen ≥ 10`, no duplicate accounts, `trader` signs, `checkMarket`
    (owned by this program and writable, so it fails while the market is delegated), `asset ≤ 1`,
    `amount > 0`, `vault` / `mint` equal the header's keys for `asset`, and the token program is
    classic SPL Token. Returns `asset` as a `UInt64`. -/
@[noinline] def checkTransfer (trader market user vault mint tokenProg : AccountView) (progId ixPtr : Ptr)
    (ixLen : UInt64) : SolanaM UInt64 := do
  SolanaM.require (ixLen >= 10) Err.invalidInstructionData
  AccountView.requireNonDup trader
  AccountView.requireNonDup market
  AccountView.requireNonDup user
  AccountView.requireNonDup vault
  AccountView.requireNonDup mint
  AccountView.requireNonDup tokenProg
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  checkMarket market progId
  let asset ← loadU8 ixPtr 1
  SolanaM.require (asset <= ASSET_QUOTE) Err.invalidArgument
  SolanaM.require ((← loadU64 ixPtr 2) > 0) Err.invalidArgument
  let a := asset.toUInt64
  let hdr := AccountView.dataPtr market
  SolanaM.require (← pubkeyEq (hdr + offBaseVault + a * 32) (AccountView.keyPtr vault)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (hdr + offBaseMint + a * 32) (AccountView.keyPtr mint)) Err.invalidAccountData
  checkTokenProg tokenProg
  return a

/-- `op = 7` (base layer, market not delegated): move `amount` of `asset` (0 base, 1 quote) from
    the trader's token account into the market's vault (`TransferChecked` signed by the trader)
    and credit the trader's free balance. A trader not yet in the table is registered first if a
    slot is free; otherwise the deposit fails (`AccountDataTooSmall`) before anything is written.
    Accounts `[trader(S), market(W), trader_token(W), vault(W), mint, token_program]`,
    data `[7, asset u8, amount u64]`. -/
@[noinline] def processDeposit (trader market src vault mint tokenProg : AccountView) (progId ixPtr : Ptr)
    (ixLen : UInt64) : SolanaM Unit := do
  let a ← checkTransfer trader market src vault mint tokenProg progId ixPtr ixLen
  let amount ← loadU64 ixPtr 2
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
  let freeOff := trOffBaseFree + a * 16
  storeU64 tp freeOff (← checkedAdd64 (← loadU64 tp freeOff) amount)
  AccountView.writeDataU64 market offSeq (← checkedAdd64 (← AccountView.readDataU64 market offSeq) 1)
  let decimals ← AccountView.readDataU8 market (offBaseDecimals + a)
  Token.vaultDeposit tokenProg src mint vault trader amount decimals

/-- `op = 8` (base layer, market not delegated): debit `amount` of `asset` from the trader's free
    balance (never its locked balance) and move it from the vault to `dst` with `TransferChecked`
    signed by the vault authority PDA. `dst` must be a 165-byte token account whose token owner
    is the trader, and neither vault.
    Accounts `[trader(S), market(W), dst(W), vault(W), mint, token_program, vault_authority]`,
    data `[8, asset u8, amount u64]`. -/
@[noinline] def processWithdraw (trader market dst vault mint tokenProg vaultAuth : AccountView)
    (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let a ← checkTransfer trader market dst vault mint tokenProg progId ixPtr ixLen
  AccountView.requireNonDup vaultAuth
  let amount ← loadU64 ixPtr 2
  let hdr := AccountView.dataPtr market
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr dst) (hdr + offBaseVault))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr dst) (hdr + offQuoteVault))) Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen dst) == Token.TOKEN_ACCOUNT_LEN) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr dst + Token.accOffOwner) (AccountView.keyPtr trader))
    Err.illegalOwner
  let numTraders ← AccountView.readDataU64 market offNumTraders
  SolanaM.require (numTraders <= MAX_TRADERS) Err.invalidAccountData
  let idx ← findTraderLoop market (AccountView.keyPtr trader) 0 numTraders
  SolanaM.require (idx < MAX_TRADERS) Err.uninitializedAccount
  let tp := traderPtr market idx
  let freeOff := trOffBaseFree + a * 16
  storeU64 tp freeOff (← checkedSub64 (← loadU64 tp freeOff) amount Err.insufficientFunds)
  AccountView.writeDataU64 market offSeq (← checkedAdd64 (← AccountView.readDataU64 market offSeq) 1)
  let decimals ← AccountView.readDataU8 market (offBaseDecimals + a)
  let vaultBump ← AccountView.readDataU8 market offVaultBump
  Token.vaultWithdrawSigned tokenProg vault mint dst vaultAuth amount decimals VAULT_TAG
    (AccountView.keyPtr market) vaultBump

@[inline] def handleDeposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let market    ← AccountView.nextCursor a0
  let src       ← AccountView.nextCursor market
  let vault     ← AccountView.nextCursor src
  let mint      ← AccountView.nextCursor vault
  let tokenProg ← AccountView.nextCursor mint
  processDeposit a0 market src vault mint tokenProg progId ixPtr ixLen

@[inline] def handleWithdraw (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let market    ← AccountView.nextCursor a0
  let dst       ← AccountView.nextCursor market
  let vault     ← AccountView.nextCursor dst
  let mint      ← AccountView.nextCursor vault
  let tokenProg ← AccountView.nextCursor mint
  let vaultAuth ← AccountView.nextCursor tokenProg
  processWithdraw a0 market dst vault mint tokenProg vaultAuth progId ixPtr ixLen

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
