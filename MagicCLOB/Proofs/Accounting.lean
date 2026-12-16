/-
  MagicCLOB.Proofs.Accounting
  Conservation and solvency of the ledger accounting, on an exact `Nat` model of the lock /
  unlock / fill steps in `MagicCLOB.Engine` and `MagicCLOB.Handlers`. These theorems are about
  the model, not the compiled code; they hold for every `ClobConfig` because no step depends on it.
-/
namespace MagicSVM.Clob.Proofs

structure TraderBal where
  baseFree    : Nat
  baseLocked  : Nat
  quoteFree   : Nat
  quoteLocked : Nat

def TraderBal.totalBase (b : TraderBal) : Nat := b.baseFree + b.baseLocked
def TraderBal.totalQuote (b : TraderBal) : Nat := b.quoteFree + b.quoteLocked

/-- Exact bid-taker fill settlement matching `settleOneFill` (`takerSide == SIDE_BID`):
    Taker locked `fillQty * takerPrice` quote, pays `fillQty * makerPrice` to maker,
    and receives `(takerPrice - makerPrice) * fillQty` price-improvement refund. -/
def settleBidFill (taker maker : TraderBal) (takerPrice makerPrice fillQty : Nat) :
    TraderBal × TraderBal :=
  let execQuote   := fillQty * makerPrice
  let lockedCost  := fillQty * takerPrice
  let improvement := lockedCost - execQuote
  let taker' : TraderBal := {
    baseFree    := taker.baseFree + fillQty
    baseLocked  := taker.baseLocked
    quoteFree   := taker.quoteFree + improvement
    quoteLocked := taker.quoteLocked - lockedCost
  }
  let maker' : TraderBal := {
    baseFree    := maker.baseFree
    baseLocked  := maker.baseLocked - fillQty
    quoteFree   := maker.quoteFree + execQuote
    quoteLocked := maker.quoteLocked
  }
  (taker', maker')

/-- Exact ask-taker fill settlement matching `settleOneFill` (`takerSide == SIDE_ASK`):
    Taker locked `fillQty` base, Maker locked `fillQty * makerPrice` quote at maker's bid price. -/
def settleAskFill (taker maker : TraderBal) (makerPrice fillQty : Nat) :
    TraderBal × TraderBal :=
  let execQuote := fillQty * makerPrice
  let taker' : TraderBal := {
    baseFree    := taker.baseFree
    baseLocked  := taker.baseLocked - fillQty
    quoteFree   := taker.quoteFree + execQuote
    quoteLocked := taker.quoteLocked
  }
  let maker' : TraderBal := {
    baseFree    := maker.baseFree + fillQty
    baseLocked  := maker.baseLocked
    quoteFree   := maker.quoteFree
    quoteLocked := maker.quoteLocked - execQuote
  }
  (taker', maker')

/-- Lock collateral on order entry (bid locks `qty * price` quote; ask locks `qty` base). -/
def lockCollateral (b : TraderBal) (isBid : Bool) (price qty : Nat) : TraderBal :=
  if isBid then
    { b with quoteFree := b.quoteFree - price * qty, quoteLocked := b.quoteLocked + price * qty }
  else
    { b with baseFree := b.baseFree - qty, baseLocked := b.baseLocked + qty }

/-- Unlock collateral on cancel or partial-fill IOC remainder refund. -/
def unlockCollateral (b : TraderBal) (isBid : Bool) (price rem : Nat) : TraderBal :=
  if isBid then
    { b with quoteFree := b.quoteFree + rem * price, quoteLocked := b.quoteLocked - rem * price }
  else
    { b with baseFree := b.baseFree + rem, baseLocked := b.baseLocked - rem }

/-! ### 2. Pure Accounting-Model Conservation & Solvency Theorems -/

/-- **THEOREM 1 (`bid_fill_conserves_base_and_quote`)** -/
theorem bid_fill_conserves_base_and_quote
    (taker maker : TraderBal) (takerPrice makerPrice fillQty : Nat)
    (hCross : makerPrice ≤ takerPrice)
    (hTakerLock : fillQty * takerPrice ≤ taker.quoteLocked)
    (hMakerLock : fillQty ≤ maker.baseLocked) :
    let (t', m') := settleBidFill taker maker takerPrice makerPrice fillQty
    t'.totalBase + m'.totalBase = taker.totalBase + maker.totalBase ∧
    t'.totalQuote + m'.totalQuote = taker.totalQuote + maker.totalQuote := by
  have hExecLe : fillQty * makerPrice ≤ fillQty * takerPrice :=
    Nat.mul_le_mul_left fillQty hCross
  dsimp only [settleBidFill, TraderBal.totalBase, TraderBal.totalQuote]
  omega

/-- **THEOREM 2 (`ask_fill_conserves_base_and_quote`)** -/
theorem ask_fill_conserves_base_and_quote
    (taker maker : TraderBal) (makerPrice fillQty : Nat)
    (hTakerLock : fillQty ≤ taker.baseLocked)
    (hMakerLock : fillQty * makerPrice ≤ maker.quoteLocked) :
    let (t', m') := settleAskFill taker maker makerPrice fillQty
    t'.totalBase + m'.totalBase = taker.totalBase + maker.totalBase ∧
    t'.totalQuote + m'.totalQuote = taker.totalQuote + maker.totalQuote := by
  dsimp only [settleAskFill, TraderBal.totalBase, TraderBal.totalQuote]
  omega

/-- **THEOREM 3 (`lock_conserves_balances`)** -/
theorem lock_conserves_balances (b : TraderBal) (isBid : Bool) (price qty : Nat)
    (hBid : isBid = true → price * qty ≤ b.quoteFree)
    (hAsk : isBid = false → qty ≤ b.baseFree) :
    (lockCollateral b isBid price qty).totalBase = b.totalBase ∧
    (lockCollateral b isBid price qty).totalQuote = b.totalQuote := by
  cases b with
  | mk bf bl qf ql =>
    cases isBid
    · have h : qty ≤ bf := hAsk rfl
      simp [lockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega
    · have h : price * qty ≤ qf := hBid rfl
      simp [lockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega

/-- **THEOREM 4 (`unlock_conserves_balances`)** -/
theorem unlock_conserves_balances (b : TraderBal) (isBid : Bool) (price rem : Nat)
    (hBid : isBid = true → rem * price ≤ b.quoteLocked)
    (hAsk : isBid = false → rem ≤ b.baseLocked) :
    (unlockCollateral b isBid price rem).totalBase = b.totalBase ∧
    (unlockCollateral b isBid price rem).totalQuote = b.totalQuote := by
  cases b with
  | mk bf bl qf ql =>
    cases isBid
    · have h : rem ≤ bl := hAsk rfl
      simp [unlockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega
    · have h : rem * price ≤ ql := hBid rfl
      simp [unlockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega

/-- **THEOREM 5 (`bid_fill_price_improvement_exact`)**:
    For crossing `makerPrice ≤ takerPrice` and valid locked quote, execution at `makerPrice`
    credits `fillQty * makerPrice` to maker, refunds exact `fillQty * (takerPrice - makerPrice)`
    to taker's free quote, and decrements taker's locked quote by `fillQty * takerPrice`. -/
theorem bid_fill_price_improvement_exact
    (taker maker : TraderBal) (takerPrice makerPrice fillQty : Nat)
    (hCross : makerPrice ≤ takerPrice)
    (hTakerLock : fillQty * takerPrice ≤ taker.quoteLocked) :
    let (t', m') := settleBidFill taker maker takerPrice makerPrice fillQty
    m'.quoteFree = maker.quoteFree + fillQty * makerPrice ∧
    t'.quoteFree = taker.quoteFree + fillQty * (takerPrice - makerPrice) ∧
    t'.quoteLocked + fillQty * takerPrice = taker.quoteLocked ∧
    fillQty * makerPrice + fillQty * (takerPrice - makerPrice) = fillQty * takerPrice := by
  have hExecLe : fillQty * makerPrice ≤ fillQty * takerPrice :=
    Nat.mul_le_mul_left fillQty hCross
  dsimp only [settleBidFill]
  rw [Nat.mul_sub_left_distrib]
  refine ⟨rfl, rfl, by omega, by omega⟩

/-- **THEOREM 6 (`bid_fill_preserves_remaining_collateral_solvency`)** -/
theorem bid_fill_preserves_remaining_collateral_solvency
    (taker maker : TraderBal) (takerPrice makerPrice remQty fillQty : Nat)
    (hLock : remQty * takerPrice ≤ taker.quoteLocked) :
    let (t', _) := settleBidFill taker maker takerPrice makerPrice fillQty
    (remQty - fillQty) * takerPrice ≤ t'.quoteLocked := by
  dsimp only [settleBidFill]
  rw [Nat.sub_mul]
  omega

/-- **THEOREM 7 (`cancel_after_lock_exact_roundtrip`)** -/
theorem cancel_after_lock_exact_roundtrip (b : TraderBal) (isBid : Bool) (price qty : Nat)
    (hBid : isBid = true → price * qty ≤ b.quoteFree)
    (hAsk : isBid = false → qty ≤ b.baseFree) :
    unlockCollateral (lockCollateral b isBid price qty) isBid price qty = b := by
  cases b with
  | mk bf bl qf ql =>
    cases isBid
    · have h : qty ≤ bf := hAsk rfl
      simp only [lockCollateral, unlockCollateral, Bool.false_eq_true, ↓reduceIte]
      congr 1 <;> omega
    · have h : price * qty ≤ qf := hBid rfl
      simp only [lockCollateral, unlockCollateral, ↓reduceIte]
      have hcomm : qty * price = price * qty := Nat.mul_comm qty price
      rw [hcomm]
      congr 1 <;> omega

end MagicSVM.Clob.Proofs
