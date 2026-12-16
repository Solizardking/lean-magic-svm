/-
  MagicCLOB.Proofs.Accounting
  Conservation and solvency of the ledger accounting, on an exact `Nat` model of the lock /
  unlock / fill steps in `MagicCLOB.Engine` and the deposit / withdraw steps in
  `MagicCLOB.Handlers`. These theorems are about the model, not the compiled code; they hold for
  every `ClobConfig` because no step depends on it.

  Custody invariant (per asset): `ledger ≤ vault`, where `ledger = Σ(free + locked)` over traders
  and `vault` is the vault token account's amount; equality holds absent direct donations to the
  vault. Section 3 proves every custody step preserves it.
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

/-! ### 3. Token custody: deposit, withdraw, donation -/

/-- Both vault balances and the trader table (in index order). -/
structure Custody where
  baseVault  : Nat
  quoteVault : Nat
  traders    : List TraderBal

def zeroBal : TraderBal := ⟨0, 0, 0, 0⟩

/-- Trader `i`'s balances (`zeroBal` past the end). -/
def balAt : List TraderBal → Nat → TraderBal
  | [], _ => zeroBal
  | b :: _, 0 => b
  | _ :: bs, i + 1 => balAt bs i

/-- Apply `f` to trader `i` (no-op past the end). -/
def updateAt : List TraderBal → Nat → (TraderBal → TraderBal) → List TraderBal
  | [], _, _ => []
  | b :: bs, 0, f => f b :: bs
  | b :: bs, i + 1, f => b :: updateAt bs i f

def ledgerBase (ts : List TraderBal) : Nat := (ts.map TraderBal.totalBase).sum
def ledgerQuote (ts : List TraderBal) : Nat := (ts.map TraderBal.totalQuote).sum

/-- Every ledger unit is backed by a vault token, per asset. -/
def Custody.Solvent (c : Custody) : Prop :=
  ledgerBase c.traders ≤ c.baseVault ∧ ledgerQuote c.traders ≤ c.quoteVault

/-- Ledger and vaults agree exactly, per asset (no donations). -/
def Custody.Exact (c : Custody) : Prop :=
  ledgerBase c.traders = c.baseVault ∧ ledgerQuote c.traders = c.quoteVault

/-- Credit `amt` to the free balance of one asset. -/
def creditFree (isBase : Bool) (amt : Nat) (b : TraderBal) : TraderBal :=
  if isBase then { b with baseFree := b.baseFree + amt } else { b with quoteFree := b.quoteFree + amt }

/-- Debit `amt` from the free balance of one asset. -/
def debitFree (isBase : Bool) (amt : Nat) (b : TraderBal) : TraderBal :=
  if isBase then { b with baseFree := b.baseFree - amt } else { b with quoteFree := b.quoteFree - amt }

def freeOf (isBase : Bool) (b : TraderBal) : Nat := if isBase then b.baseFree else b.quoteFree

/-- First deposit of a new trader: a zero record is appended (the program's self-registration). -/
def register (c : Custody) : Custody := { c with traders := c.traders ++ [zeroBal] }

/-- `processDeposit` for trader `i` (already registered): the vault receives exactly `amt`
    (`vaultDeposit` checks this) and trader `i`'s free balance is credited `amt`. -/
def deposit (c : Custody) (i : Nat) (isBase : Bool) (amt : Nat) : Custody :=
  { baseVault  := if isBase then c.baseVault + amt else c.baseVault
    quoteVault := if isBase then c.quoteVault else c.quoteVault + amt
    traders    := updateAt c.traders i (creditFree isBase amt) }

/-- `processWithdraw` for trader `i`: fails (`none`, `InsufficientFunds`) unless `amt` is at most
    the trader's free balance; otherwise debits free and the vault sends exactly `amt`. -/
def withdraw (c : Custody) (i : Nat) (isBase : Bool) (amt : Nat) : Option Custody :=
  if amt ≤ freeOf isBase (balAt c.traders i) then
    some { baseVault  := if isBase then c.baseVault - amt else c.baseVault
           quoteVault := if isBase then c.quoteVault else c.quoteVault - amt
           traders    := updateAt c.traders i (debitFree isBase amt) }
  else none

/-- A direct transfer of `d` tokens into a vault, bypassing the program. -/
def donate (c : Custody) (isBase : Bool) (d : Nat) : Custody :=
  if isBase then { c with baseVault := c.baseVault + d } else { c with quoteVault := c.quoteVault + d }

theorem sum_updateAt (g : TraderBal → Nat) (f : TraderBal → TraderBal) :
    ∀ (ts : List TraderBal) (i : Nat), i < ts.length →
      ((updateAt ts i f).map g).sum + g (balAt ts i) = (ts.map g).sum + g (f (balAt ts i))
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: bs, 0, _ => by simp only [updateAt, balAt, List.map_cons, List.sum_cons]; omega
  | b :: bs, i + 1, h => by
    have ih := sum_updateAt g f bs i (by simp at h; omega)
    simp only [updateAt, balAt, List.map_cons, List.sum_cons]
    omega

theorem balAt_updateAt_other (f : TraderBal → TraderBal) :
    ∀ (ts : List TraderBal) (i j : Nat), j ≠ i → balAt (updateAt ts i f) j = balAt ts j
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: bs, i + 1, j + 1, h => balAt_updateAt_other f bs i j (fun e => h (by rw [e]))

theorem updateAt_of_ge (f : TraderBal → TraderBal) :
    ∀ (ts : List TraderBal) (i : Nat), ts.length ≤ i → updateAt ts i f = ts
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | b :: bs, i + 1, h => by
    simp only [updateAt]; rw [updateAt_of_ge f bs i (by simp at h; omega)]

theorem balAt_of_ge : ∀ (ts : List TraderBal) (i : Nat), ts.length ≤ i → balAt ts i = zeroBal
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: bs, i + 1, h => balAt_of_ge bs i (by simp at h; omega)

theorem balAt_updateAt_same (f : TraderBal → TraderBal) :
    ∀ (ts : List TraderBal) (i : Nat), i < ts.length → balAt (updateAt ts i f) i = f (balAt ts i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: bs, i + 1, h => balAt_updateAt_same f bs i (by simp at h; omega)

/-- **THEOREM 21 (`register_preserves_ledger`)**: self-registration adds a zero record, so the
    ledger (and solvency / exactness) is unchanged. -/
theorem register_preserves_ledger (c : Custody) :
    ledgerBase (register c).traders = ledgerBase c.traders ∧
    ledgerQuote (register c).traders = ledgerQuote c.traders := by
  simp [register, ledgerBase, ledgerQuote, zeroBal, TraderBal.totalBase, TraderBal.totalQuote]

/-- **THEOREM 22 (`deposit_conserves`)**: a deposit of `amt` adds exactly `amt` to both the
    vault and the ledger of the deposited asset, and changes neither for the other asset. -/
theorem deposit_conserves (c : Custody) (i : Nat) (isBase : Bool) (amt : Nat) (hi : i < c.traders.length) :
    let c' := deposit c i isBase amt
    ledgerBase c'.traders = ledgerBase c.traders + (if isBase then amt else 0) ∧
    c'.baseVault = c.baseVault + (if isBase then amt else 0) ∧
    ledgerQuote c'.traders = ledgerQuote c.traders + (if isBase then 0 else amt) ∧
    c'.quoteVault = c.quoteVault + (if isBase then 0 else amt) := by
  have eb : ∀ b, (creditFree isBase amt b).totalBase = b.totalBase + (if isBase then amt else 0) := by
    intro b; cases isBase <;> simp [creditFree, TraderBal.totalBase] <;> omega
  have eq : ∀ b, (creditFree isBase amt b).totalQuote = b.totalQuote + (if isBase then 0 else amt) := by
    intro b; cases isBase <;> simp [creditFree, TraderBal.totalQuote] <;> omega
  have hb := sum_updateAt TraderBal.totalBase (creditFree isBase amt) c.traders i hi
  have hq := sum_updateAt TraderBal.totalQuote (creditFree isBase amt) c.traders i hi
  rw [eb] at hb
  rw [eq] at hq
  simp only [deposit, ledgerBase, ledgerQuote]
  cases isBase <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb hq ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- **THEOREM 23 (`deposit_preserves_custody`)**: deposits preserve solvency and exactness. -/
theorem deposit_preserves_custody (c : Custody) (i : Nat) (isBase : Bool) (amt : Nat)
    (hi : i < c.traders.length) :
    (c.Solvent → (deposit c i isBase amt).Solvent) ∧ (c.Exact → (deposit c i isBase amt).Exact) := by
  have h := deposit_conserves c i isBase amt hi
  simp only [Custody.Solvent, Custody.Exact]
  cases isBase <;> simp only [deposit, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

/-- **THEOREM 24 (`withdraw_requires_free`)**: a withdrawal succeeds iff `amt` is at most the
    trader's free balance of that asset; locked balances are never available to withdraw. -/
theorem withdraw_requires_free (c : Custody) (i : Nat) (isBase : Bool) (amt : Nat) :
    (withdraw c i isBase amt).isSome ↔ amt ≤ freeOf isBase (balAt c.traders i) := by
  unfold withdraw
  split <;> simp_all

/-- **THEOREM 25 (`withdraw_never_touches_locked`)**: after a withdrawal every trader's locked
    balances, and every other trader's whole record, are unchanged. -/
theorem withdraw_never_touches_locked (c c' : Custody) (i : Nat) (isBase : Bool) (amt : Nat)
    (h : withdraw c i isBase amt = some c') (j : Nat) :
    (balAt c'.traders j).baseLocked = (balAt c.traders j).baseLocked ∧
    (balAt c'.traders j).quoteLocked = (balAt c.traders j).quoteLocked ∧
    (j ≠ i → balAt c'.traders j = balAt c.traders j) := by
  unfold withdraw at h
  split at h
  · cases h
    have other := balAt_updateAt_other (debitFree isBase amt) c.traders i j
    refine ⟨?_, ?_, other⟩ <;>
    · by_cases hji : j = i
      · subst hji
        by_cases hlen : j < c.traders.length
        · rw [balAt_updateAt_same _ _ _ hlen]; cases isBase <;> rfl
        · rw [updateAt_of_ge _ _ _ (by omega)]
      · rw [other hji]
  · cases h

/-- **THEOREM 26 (`withdraw_conserves`)**: a successful withdrawal of `amt` removes exactly
    `amt` from both the vault and the ledger of that asset (vault ≥ ledger ≥ amt), and changes
    neither for the other asset. -/
theorem withdraw_conserves (c c' : Custody) (i : Nat) (isBase : Bool) (amt : Nat)
    (hs : c.Solvent) (h : withdraw c i isBase amt = some c') :
    ledgerBase c'.traders + (if isBase then amt else 0) = ledgerBase c.traders ∧
    c'.baseVault + (if isBase then amt else 0) = c.baseVault ∧
    ledgerQuote c'.traders + (if isBase then 0 else amt) = ledgerQuote c.traders ∧
    c'.quoteVault + (if isBase then 0 else amt) = c.quoteVault := by
  unfold withdraw at h
  split at h
  · rename_i hle
    cases h
    -- Past the end the trader has zero free balance, so only `amt = 0` succeeds: a no-op.
    by_cases hi : i < c.traders.length
    case neg =>
      rw [balAt_of_ge _ _ (by omega)] at hle
      have h0 : amt = 0 := by cases isBase <;> simpa [freeOf, zeroBal] using hle
      subst h0
      rw [updateAt_of_ge _ _ _ (by omega)]
      cases isBase <;> simp
    have hb := sum_updateAt TraderBal.totalBase (debitFree isBase amt) c.traders i hi
    have hq := sum_updateAt TraderBal.totalQuote (debitFree isBase amt) c.traders i hi
    -- `amt ≤ free_i ≤ ledger ≤ vault`, so the vault subtraction does not truncate.
    have hlb := Nat.le_add_left (TraderBal.totalBase (balAt c.traders i))
      ((updateAt c.traders i (debitFree isBase amt)).map TraderBal.totalBase).sum
    have hlq := Nat.le_add_left (TraderBal.totalQuote (balAt c.traders i))
      ((updateAt c.traders i (debitFree isBase amt)).map TraderBal.totalQuote).sum
    simp only [Custody.Solvent, ledgerBase, ledgerQuote] at hs
    cases isBase <;>
      simp only [debitFree, freeOf, TraderBal.totalBase, TraderBal.totalQuote, Bool.false_eq_true,
        ↓reduceIte, ledgerBase, ledgerQuote] at hle hb hq hlb hlq ⊢ <;> omega
  · cases h

/-- **THEOREM 27 (`withdraw_preserves_custody`)**: withdrawals preserve solvency and exactness. -/
theorem withdraw_preserves_custody (c c' : Custody) (i : Nat) (isBase : Bool) (amt : Nat)
    (hs : c.Solvent) (h : withdraw c i isBase amt = some c') :
    c'.Solvent ∧ (c.Exact → c'.Exact) := by
  have w := withdraw_conserves c c' i isBase amt hs h
  simp only [Custody.Solvent, Custody.Exact] at hs ⊢
  cases isBase <;> simp only [Bool.false_eq_true, ↓reduceIte] at w <;> omega

/-- **THEOREM 28 (`donation_preserves_solvency`)**: tokens sent straight to a vault keep the
    custody solvent and do not change any trader's balance (so withdrawals are unaffected). -/
theorem donation_preserves_solvency (c : Custody) (isBase : Bool) (d : Nat) (hs : c.Solvent) :
    (donate c isBase d).Solvent ∧ (donate c isBase d).traders = c.traders := by
  simp only [Custody.Solvent] at hs
  cases isBase <;> exact ⟨by simp only [donate, Custody.Solvent, Bool.false_eq_true, ↓reduceIte]; omega, rfl⟩

/-- **THEOREM 29 (`ledger_step_preserves_custody`)**: any ledger-only step that keeps the per-asset
    totals (lock, unlock, fills: theorems 1–4) leaves the vaults alone and so keeps solvency and
    exactness. -/
theorem ledger_step_preserves_custody (c : Custody) (ts : List TraderBal)
    (hb : ledgerBase ts = ledgerBase c.traders) (hq : ledgerQuote ts = ledgerQuote c.traders) :
    (c.Solvent → ({ c with traders := ts } : Custody).Solvent) ∧
    (c.Exact → ({ c with traders := ts } : Custody).Exact) := by
  simp only [Custody.Solvent, Custody.Exact, hb, hq]
  exact ⟨id, id⟩

end MagicSVM.Clob.Proofs
