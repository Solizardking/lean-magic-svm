/-
  MagicCLOB.Engine
  Matching engine over the market account: table scans, fill settlement, and the price-time
  priority matching loop with cancel-maker self-trade prevention (STP).

  Scans are tail-recursive and compile to loops. Their termination proofs all reduce to
  `sub_succ_lt`.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import MagicCLOB.Layout

open LeanSVM

namespace MagicSVM.Clob

/-- Bid (`side = 0`) crosses a resting ask iff `makerPrice ≤ takerPrice`; ask crosses a resting
    bid iff `makerPrice ≥ takerPrice`. -/
@[inline] def canMatch (takerSide : UInt8) (takerPrice makerPrice : UInt64) : Bool :=
  if takerSide == SIDE_BID then makerPrice <= takerPrice else makerPrice >= takerPrice

/-- `true` iff `(candPrice, candId)` strictly beats `(bestPrice, bestId)` for a taker on
    `takerSide`: best price first (lowest ask for a bid, highest bid for an ask), then lowest
    order id (FIFO). -/
@[inline] def isBetterMatch (takerSide : UInt8) (candPrice candId bestPrice bestId : UInt64) : Bool :=
  if takerSide == SIDE_BID then
    candPrice < bestPrice || (candPrice == bestPrice && candId < bestId)
  else
    candPrice > bestPrice || (candPrice == bestPrice && candId < bestId)

/-- Shared termination step of every `idx`-up-to-`bound` scan. -/
theorem sub_succ_lt {idx bound : UInt64} (h : ¬ bound ≤ idx) :
    (bound - (idx + 1)).toNat < (bound - idx).toNat := by
  have hlt : idx.toNat < bound.toNat := by
    have h2 : ¬ (bound.toNat ≤ idx.toNat) := fun hc => h (UInt64.le_iff_toNat_le.mpr hc)
    omega
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
    have : bound.toNat < 2 ^ 64 := bound.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hle1 : idx ≤ bound := UInt64.le_iff_toNat_le.mpr (by omega)
  have hle2 : idx + 1 ≤ bound := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hadd]
  omega

variable [ClobConfig]

/-- Index in `[idx, numTraders)` of the trader whose owner key is at `keyPtr`, or `MAX_TRADERS`. -/
def findTraderLoop (market : AccountView) (keyPtr : Ptr) (idx numTraders : UInt64) : SolanaM UInt64 := do
  if h : idx >= numTraders then
    return MAX_TRADERS
  else if (← pubkeyEq (traderPtr market idx) keyPtr) then
    return idx
  else
    findTraderLoop market keyPtr (idx + 1) numTraders
termination_by (numTraders - idx).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- First empty order slot in `[idx, MAX_ORDERS)`, or `MAX_ORDERS` if the book is full. -/
def findFreeOrderSlot (market : AccountView) (idx : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return MAX_ORDERS
  else if (← loadU8 (orderPtr market idx) ordOffActive) == 0 then
    return idx
  else
    findFreeOrderSlot market (idx + 1)
termination_by (MAX_ORDERS - idx).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- Active order slot in `[idx, MAX_ORDERS)` with id `targetId`, or `MAX_ORDERS`. -/
def findOrderById (market : AccountView) (targetId idx : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return MAX_ORDERS
  else
    let op := orderPtr market idx
    if (← loadU8 op ordOffActive) == 1 && (← loadU64 op ordOffOrderId) == targetId then
      return idx
    else
      findOrderById market targetId (idx + 1)
termination_by (MAX_ORDERS - idx).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- `acc` + number of active orders of `traderIdx` in slots `[idx, MAX_ORDERS)`. -/
def countTraderOrders (market : AccountView) (traderIdx idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return acc
  else
    let op := orderPtr market idx
    let mine := (← loadU8 op ordOffActive) == 1 && (← loadU8 op ordOffTraderIdx).toUInt64 == traderIdx
    countTraderOrders market traderIdx (idx + 1) (if mine then acc + 1 else acc)
termination_by (MAX_ORDERS - idx).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- Best crossing resting order for `(takerSide, takerPrice)` in slots `[idx, MAX_ORDERS)`, the
    taker's own orders included (so STP can cancel them), or `MAX_ORDERS` if none crosses. -/
def findBestMatchLoop (market : AccountView) (takerSide : UInt8) (takerPrice : UInt64)
    (idx bestSlot bestPrice bestId : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return bestSlot
  else
    let op := orderPtr market idx
    let act ← loadU8 op ordOffActive
    let oSide ← loadU8 op ordOffSide
    let oPrice ← loadU64 op ordOffPrice
    let oId ← loadU64 op ordOffOrderId
    if act == 1 && oSide != takerSide && canMatch takerSide takerPrice oPrice &&
        (bestSlot == MAX_ORDERS || isBetterMatch takerSide oPrice oId bestPrice bestId) then
      findBestMatchLoop market takerSide takerPrice (idx + 1) idx oPrice oId
    else
      findBestMatchLoop market takerSide takerPrice (idx + 1) bestSlot bestPrice bestId
termination_by (MAX_ORDERS - idx).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- Settle one fill between distinct traders at `makerPrice`: `fillQty` base against
    `fillQty * makerPrice` quote. A bid taker locked `fillQty * takerPrice` and gets the price
    improvement `fillQty * (takerPrice - makerPrice)` back. Updates the trade statistics. -/
@[noinline] def settleOneFill (market : AccountView) (takerSide : UInt8)
    (takerIdx makerIdx takerPrice makerPrice fillQty : UInt64) : SolanaM Unit := do
  let takerP := traderPtr market takerIdx
  let makerP := traderPtr market makerIdx
  let execQuote ← checkedMul64 fillQty makerPrice
  if takerSide == SIDE_BID then
    let takerLockedCost ← checkedMul64 fillQty takerPrice
    let improvement ← checkedSub64 takerLockedCost execQuote
    let tQLock' ← checkedSub64 (← loadU64 takerP trOffQuoteLocked) takerLockedCost Err.insufficientFunds
    let tQFree' ← checkedAdd64 (← loadU64 takerP trOffQuoteFree) improvement
    let tBFree' ← checkedAdd64 (← loadU64 takerP trOffBaseFree) fillQty
    let mBLock' ← checkedSub64 (← loadU64 makerP trOffBaseLocked) fillQty Err.insufficientFunds
    let mQFree' ← checkedAdd64 (← loadU64 makerP trOffQuoteFree) execQuote
    storeU64 takerP trOffQuoteLocked tQLock'
    storeU64 takerP trOffQuoteFree   tQFree'
    storeU64 takerP trOffBaseFree    tBFree'
    storeU64 makerP trOffBaseLocked  mBLock'
    storeU64 makerP trOffQuoteFree   mQFree'
  else
    let tBLock' ← checkedSub64 (← loadU64 takerP trOffBaseLocked) fillQty Err.insufficientFunds
    let tQFree' ← checkedAdd64 (← loadU64 takerP trOffQuoteFree) execQuote
    let mQLock' ← checkedSub64 (← loadU64 makerP trOffQuoteLocked) execQuote Err.insufficientFunds
    let mBFree' ← checkedAdd64 (← loadU64 makerP trOffBaseFree) fillQty
    storeU64 takerP trOffBaseLocked  tBLock'
    storeU64 takerP trOffQuoteFree   tQFree'
    storeU64 makerP trOffQuoteLocked mQLock'
    storeU64 makerP trOffBaseFree    mBFree'
  let trades' ← checkedAdd64 (← AccountView.readDataU64 market offTotalTrades) 1
  let bVol'   ← checkedAdd64 (← AccountView.readDataU64 market offTotalBaseVol) fillQty
  let qVol'   ← checkedAdd64 (← AccountView.readDataU64 market offTotalQuoteVol) execQuote
  AccountView.writeDataU64 market offTotalTrades   trades'
  AccountView.writeDataU64 market offTotalBaseVol  bVol'
  AccountView.writeDataU64 market offTotalQuoteVol qVol'
  AccountView.writeDataU64 market offLastPrice     makerPrice
  AccountView.writeDataU64 market offLastQty       fillQty
  AccountView.writeDataU8  market offLastSide      takerSide

/-- Return trader `idx`'s collateral for `rem` units of a `side` order at `price` from locked to
    free (bid: `rem * price` quote, ask: `rem` base). -/
@[noinline] def releaseLocked (market : AccountView) (idx : UInt64) (side : UInt8) (price rem : UInt64) :
    SolanaM Unit := do
  let tp := traderPtr market idx
  if side == SIDE_BID then
    let refund ← checkedMul64 rem price
    let qLock' ← checkedSub64 (← loadU64 tp trOffQuoteLocked) refund
    let qFree' ← checkedAdd64 (← loadU64 tp trOffQuoteFree) refund
    storeU64 tp trOffQuoteLocked qLock'
    storeU64 tp trOffQuoteFree   qFree'
  else
    let bLock' ← checkedSub64 (← loadU64 tp trOffBaseLocked) rem
    let bFree' ← checkedAdd64 (← loadU64 tp trOffBaseFree) rem
    storeU64 tp trOffBaseLocked bLock'
    storeU64 tp trOffBaseFree   bFree'

/-- Unlock a resting order's remaining collateral to its owner and free the slot. -/
@[noinline] def cancelMakerSlot (market : AccountView) (slot : UInt64) : SolanaM Unit := do
  let mp := orderPtr market slot
  releaseLocked market (← loadU8 mp ordOffTraderIdx).toUInt64 (← loadU8 mp ordOffSide)
    (← loadU64 mp ordOffPrice) (← loadU64 mp ordOffRemaining)
  storeU8 mp ordOffActive 0

/-- Match against the best crossing resting order (or cancel it if it is the taker's own: STP)
    until `remQty = 0`, nothing crosses, or `fuel = 0`. Returns the unfilled quantity. -/
def matchLoop (market : AccountView) (takerSide : UInt8) (takerIdx takerPrice remQty fuel : UInt64) :
    SolanaM UInt64 := do
  if h : remQty == 0 || fuel == 0 then
    return remQty
  else
    let bestSlot ← findBestMatchLoop market takerSide takerPrice 0 MAX_ORDERS 0 0
    if bestSlot >= MAX_ORDERS then
      return remQty
    else
      let mp := orderPtr market bestSlot
      let makerIdx := (← loadU8 mp ordOffTraderIdx).toUInt64
      if makerIdx == takerIdx then
        cancelMakerSlot market bestSlot
        matchLoop market takerSide takerIdx takerPrice remQty (fuel - 1)
      else
        let makerPrice ← loadU64 mp ordOffPrice
        let makerRem   ← loadU64 mp ordOffRemaining
        let fillQty    := if remQty <= makerRem then remQty else makerRem
        settleOneFill market takerSide takerIdx makerIdx takerPrice makerPrice fillQty
        storeU64 mp ordOffRemaining (makerRem - fillQty)
        if makerRem - fillQty == 0 then
          storeU8 mp ordOffActive 0
        matchLoop market takerSide takerIdx takerPrice (remQty - fillQty) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have hfuel : fuel.toNat ≠ 0 := by
      intro hz
      apply h
      simp [UInt64.toNat_inj.mp (by rw [hz]; rfl : fuel.toNat = (0 : UInt64).toNat)]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ fuel.toNat; omega))]
    change fuel.toNat - 1 < fuel.toNat
    omega

end MagicSVM.Clob
