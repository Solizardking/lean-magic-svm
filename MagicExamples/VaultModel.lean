/-
  MagicExamples.VaultModel — a pure `Nat` model of `MagicExamples.Vault`'s accounting and its
  conservation theorems.

  The model is the vault token amount plus the ledger's slot balances. Each operation mirrors the
  guard and effect of the compiled handler (slot index in range, `amount > 0`, withdrawals bounded
  by the slot balance and by the vault, transfers between distinct slots); signer, owner and
  account checks are not modelled. These theorems are about this model, not about the compiled
  sBPF program: the harness (`harness/tests/vault_*.rs`) checks the same invariant against the
  real program after every instruction.
-/
namespace MagicExamples.VaultModel

structure State where
  /-- Token amount of the vault account. -/
  vault : Nat
  /-- Slot balances. -/
  ledger : List Nat

namespace State

/-- Σ slot balances. -/
def total (s : State) : Nat := s.ledger.sum

/-- Balance of slot `i` (0 past the end). -/
def bal (s : State) (i : Nat) : Nat := s.ledger.getD i 0

/-- Deposit: credit slot `i` and move `a` tokens into the vault. -/
def deposit (s : State) (i a : Nat) : Option State :=
  if i < s.ledger.length ∧ 0 < a then
    some { vault := s.vault + a, ledger := s.ledger.set i (s.bal i + a) }
  else none

/-- Withdraw: debit slot `i` and move `a` tokens out of the vault. -/
def withdraw (s : State) (i a : Nat) : Option State :=
  if i < s.ledger.length ∧ 0 < a ∧ a ≤ s.bal i ∧ a ≤ s.vault then
    some { vault := s.vault - a, ledger := s.ledger.set i (s.bal i - a) }
  else none

/-- Transfer: move `a` of ledger balance from slot `i` to slot `j`; no tokens move. -/
def transfer (s : State) (i j a : Nat) : Option State :=
  if i < s.ledger.length ∧ j < s.ledger.length ∧ i ≠ j ∧ 0 < a ∧ a ≤ s.bal i then
    some { s with ledger := (s.ledger.set i (s.bal i - a)).set j (s.bal j + a) }
  else none

/-- Someone sends `a` tokens straight to the vault (no instruction of the program runs). -/
def donate (s : State) (a : Nat) : State := { s with vault := s.vault + a }

/-- The custody invariant: the vault holds at least what the ledger owes. -/
def Inv (s : State) : Prop := s.total ≤ s.vault

theorem sum_set (l : List Nat) (i v : Nat) (h : i < l.length) :
    (l.set i v).sum + l.getD i 0 = l.sum + v := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.getD_cons_zero, List.sum_cons]; omega
    | succ k =>
      simp only [List.set_cons_succ, List.getD_cons_succ, List.sum_cons, List.length_cons] at h ⊢
      have := ih k (by omega)
      omega

theorem deposit_conserves {s s' : State} {i a : Nat} (h : s.deposit i a = some s') :
    s'.vault = s.vault + a ∧ s'.total = s.total + a := by
  unfold deposit at h
  split at h
  · cases h
    have := sum_set s.ledger i (s.bal i + a) (by omega)
    have hi : s.ledger.getD i 0 = s.bal i := rfl
    refine ⟨rfl, ?_⟩
    show (s.ledger.set i (s.bal i + a)).sum = s.ledger.sum + a
    omega
  · cases h

theorem withdraw_conserves {s s' : State} {i a : Nat} (h : s.withdraw i a = some s') :
    s'.vault + a = s.vault ∧ s'.total + a = s.total := by
  unfold withdraw at h
  split at h
  · cases h
    rename_i hg
    have := sum_set s.ledger i (s.bal i - a) hg.1
    have hi : s.ledger.getD i 0 = s.bal i := rfl
    show s.vault - a + a = s.vault ∧ (s.ledger.set i (s.bal i - a)).sum + a = s.ledger.sum
    omega
  · cases h

/-- A withdrawal never takes more than the slot's balance. -/
theorem withdraw_le_bal {s s' : State} {i a : Nat} (h : s.withdraw i a = some s') : a ≤ s.bal i := by
  unfold withdraw at h
  split at h
  · omega
  · cases h

theorem withdraw_over_bal_fails {s : State} {i a : Nat} (h : s.bal i < a) : s.withdraw i a = none := by
  unfold withdraw
  split
  · omega
  · rfl

theorem transfer_conserves {s s' : State} {i j a : Nat} (h : s.transfer i j a = some s') :
    s'.vault = s.vault ∧ s'.total = s.total := by
  unfold transfer at h
  split at h
  · cases h
    rename_i hg
    have h1 := sum_set s.ledger i (s.bal i - a) hg.1
    have h2 := sum_set (s.ledger.set i (s.bal i - a)) j (s.bal j + a) (by simpa using hg.2.1)
    have hj : (s.ledger.set i (s.bal i - a)).getD j 0 = s.bal j := by
      simp [bal, List.getD_eq_getElem?_getD, hg.2.2.1]
    have hi : s.ledger.getD i 0 = s.bal i := rfl
    refine ⟨rfl, ?_⟩
    show ((s.ledger.set i (s.bal i - a)).set j (s.bal j + a)).sum = s.ledger.sum
    omega
  · cases h

theorem deposit_inv {s s' : State} {i a : Nat} (hs : s.Inv) (h : s.deposit i a = some s') : s'.Inv := by
  have := deposit_conserves h
  unfold Inv at *
  omega

theorem withdraw_inv {s s' : State} {i a : Nat} (hs : s.Inv) (h : s.withdraw i a = some s') : s'.Inv := by
  have := withdraw_conserves h
  unfold Inv at *
  omega

theorem transfer_inv {s s' : State} {i j a : Nat} (hs : s.Inv) (h : s.transfer i j a = some s') : s'.Inv := by
  have := transfer_conserves h
  unfold Inv at *
  omega

theorem donate_inv {s : State} (a : Nat) (hs : s.Inv) : (s.donate a).Inv := by
  unfold Inv donate total at *
  simp only at *
  omega

/-- Without donations the vault holds exactly what the ledger owes. -/
theorem exact_preserved {s s' : State} (hs : s.total = s.vault)
    (h : (∃ i a, s.deposit i a = some s') ∨ (∃ i a, s.withdraw i a = some s') ∨
      (∃ i j a, s.transfer i j a = some s')) : s'.total = s'.vault := by
  rcases h with ⟨i, a, h⟩ | ⟨i, a, h⟩ | ⟨i, j, a, h⟩
  · have := deposit_conserves h; omega
  · have := withdraw_conserves h; omega
  · have := transfer_conserves h; omega

/-- Under the invariant the `a ≤ vault` guard of `withdraw` never binds: the slot bound implies it. -/
theorem withdraw_vault_guard_redundant {s : State} {i a : Nat} (hs : s.Inv) (hi : i < s.ledger.length)
    (ha : a ≤ s.bal i) : a ≤ s.vault := by
  have := sum_set s.ledger i 0 hi
  unfold Inv total bal at *
  omega

end State

end MagicExamples.VaultModel
