/-
  MagicSVM.Proofs.Guard
  Reusable `SolanaM` step lemmas for proving that a handler rejects bad input *before* it writes
  anything (exact error code, unchanged `SvmState`), plus such guard theorems for MagicSVM's own
  entry points.

  Upstream `SolanaM.runEntry` maps an error code of `0` to `Err.customBase`, so guard theorems are
  stated on the step result (`f … s = .err e s`) and lifted with `runEntry_of_err` (needs `e ≠ 0`).
-/
import LeanSVM.Runtime
import LeanSVM.Input
import MagicSVM.Consts
import MagicSVM.Intent
import MagicSVM.Undelegate
import MagicSVM.Delegate

open LeanSVM

namespace MagicSVM.Proofs

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {a : α}
    (h : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = f a s1
  unfold SolanaM.bind; rw [h]

theorem bind_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {e : UInt64}
    (h : m s = .err e s1) : (m >>= f) s = .err e s1 := by
  change SolanaM.bind m f s = .err e s1
  unfold SolanaM.bind; rw [h]

theorem require_true {c : Bool} {e : UInt64} (s : SvmState) (hc : c = true) :
    SolanaM.require c e s = .ok () s := by
  unfold SolanaM.require; rw [hc]; rfl

theorem require_false {c : Bool} {e : UInt64} (s : SvmState) (hc : c = false) :
    SolanaM.require c e s = .err e s := by
  unfold SolanaM.require; rw [hc]; rfl

theorem requireNonDup_ok {acc : AccountView} {err : UInt64} {s : SvmState}
    (h : s.readU8 acc = ABI.nonDupMarker) : AccountView.requireNonDup acc err s = .ok () s := by
  unfold AccountView.requireNonDup rawLoadU8
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, SolanaM.require, h]

theorem requireNonDup_err {acc : AccountView} {err : UInt64} {s : SvmState}
    (h : s.readU8 acc ≠ ABI.nonDupMarker) : AccountView.requireNonDup acc err s = .err err s := by
  unfold AccountView.requireNonDup rawLoadU8
  simp [Bind.bind, SolanaM.bind, SolanaM.fail, SolanaM.require, h]

theorem isSigner_eq (acc : AccountView) (s : SvmState) :
    AccountView.isSigner acc s = .ok (s.readU8 (acc + ABI.accIsSignerOffset) != 0) s := by
  unfold AccountView.isSigner rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure]

theorem pubkeyEq_true {p1 p2 : Ptr} {s : SvmState}
    (h0 : s.readU64 p1 = s.readU64 p2) (h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8))
    (h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)) (h3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) :
    pubkeyEq p1 p2 s = .ok true s := by
  unfold pubkeyEq rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3]

theorem pubkeyEq_false {p1 p2 : Ptr} {s : SvmState}
    (hne : s.readU64 p1 ≠ s.readU64 p2 ∨ s.readU64 (p1 + 8) ≠ s.readU64 (p2 + 8) ∨
           s.readU64 (p1 + 16) ≠ s.readU64 (p2 + 16) ∨ s.readU64 (p1 + 24) ≠ s.readU64 (p2 + 24)) :
    pubkeyEq p1 p2 s = .ok false s := by
  unfold pubkeyEq rawLoadU64
  by_cases h0 : s.readU64 p1 = s.readU64 p2
  · by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · have h3 : s.readU64 (p1 + 24) ≠ s.readU64 (p2 + 24) := by
          rcases hne with h | h | h | h <;> first | exact absurd h0 h | exact absurd h1 h | exact absurd h2 h | exact h
        simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3]
      · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2]
    · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1]
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0]

/-- Upstream `runEntry` reports a non-zero error code unchanged. -/
theorem runEntry_of_err {m : SolanaM Unit} {s s' : SvmState} {e : UInt64}
    (h : m s = .err e s') (hne : e ≠ 0) : SolanaM.runEntry m s = (e, s') := by
  unfold SolanaM.runEntry; rw [h]
  simp [hne]

/-- Upstream `runEntry` maps error code `0` to `Err.customBase` (never Solana success). -/
theorem runEntry_of_err_zero {m : SolanaM Unit} {s s' : SvmState}
    (h : m s = .err 0 s') : SolanaM.runEntry m s = (Err.customBase, s') := by
  unfold SolanaM.runEntry; rw [h]; rfl

/-! ### Guards of MagicSVM entry points -/

/-- The undelegate callback rejects a duplicate-account stub in the `delegated` slot. -/
theorem processUndelegation_rejects_dup_delegated
    (delegated buffer payer sysProg progId cbPtr cbLen maxDataLen : UInt64) (s : SvmState)
    (hdup : s.readU8 delegated ≠ ABI.nonDupMarker) :
    processUndelegation delegated buffer payer sysProg progId cbPtr cbLen maxDataLen s =
      .err Err.invalidAccountData s := by
  unfold processUndelegation
  exact bind_err (requireNonDup_err hdup)

/-- The undelegate callback rejects a `buffer` that did not sign, before touching memory. -/
theorem processUndelegation_rejects_unsigned_buffer
    (delegated buffer payer sysProg progId cbPtr cbLen maxDataLen : UInt64) (s : SvmState)
    (hd : s.readU8 delegated = ABI.nonDupMarker) (hb : s.readU8 buffer = ABI.nonDupMarker)
    (hp : s.readU8 payer = ABI.nonDupMarker) (hs : s.readU8 sysProg = ABI.nonDupMarker)
    (hnosig : s.readU8 (buffer + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processUndelegation delegated buffer payer sysProg progId cbPtr cbLen maxDataLen) s =
      (Err.missingRequiredSignature, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processUndelegation
  rw [bind_ok (requireNonDup_ok hd), bind_ok (requireNonDup_ok hb), bind_ok (requireNonDup_ok hp),
    bind_ok (requireNonDup_ok hs), bind_ok (isSigner_eq buffer s)]
  simp only [hnosig, bne_self_eq_false]
  exact bind_err (require_false s rfl)

/-- The intent CPI rejects an account count outside `[1, 3]`. -/
theorem scheduleIntentBundle_rejects_bad_count
    (payer magicProg magicCtx accs n : UInt64) (undelegate : Bool) (s : SvmState)
    (hn : (n >= 1 && n <= 3) = false) :
    scheduleIntentBundle payer magicProg magicCtx accs n undelegate s = .err Err.invalidArgument s := by
  unfold scheduleIntentBundle
  exact bind_err (require_false s hn)

/-- Commit / commit-and-undelegate reject a payer that did not sign, before touching memory. -/
theorem scheduleIntentBundle_rejects_unsigned_payer
    (payer magicProg magicCtx accs n : UInt64) (undelegate : Bool) (s : SvmState)
    (hn : (n >= 1 && n <= 3) = true)
    (hp : s.readU8 payer = ABI.nonDupMarker) (hm : s.readU8 magicProg = ABI.nonDupMarker)
    (hc : s.readU8 magicCtx = ABI.nonDupMarker)
    (hnosig : s.readU8 (payer + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (scheduleIntentBundle payer magicProg magicCtx accs n undelegate) s =
      (Err.missingRequiredSignature, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold scheduleIntentBundle
  rw [bind_ok (require_true s hn), bind_ok (requireNonDup_ok hp), bind_ok (requireNonDup_ok hm),
    bind_ok (requireNonDup_ok hc), bind_ok (isSigner_eq payer s)]
  simp only [hnosig, bne_self_eq_false]
  exact bind_err (require_false s rfl)

/-- Committing the same account view twice is rejected before anything else (2 accounts). -/
theorem commit2_rejects_alias (payer a magicProg magicCtx : UInt64) (s : SvmState) :
    commit2 payer a a magicProg magicCtx s = .err Err.invalidArgument s := by
  unfold commit2
  exact bind_err (require_false s (by simp))

theorem commitAndUndelegate2_rejects_alias (payer a magicProg magicCtx : UInt64) (s : SvmState) :
    commitAndUndelegate2 payer a a magicProg magicCtx s = .err Err.invalidArgument s := by
  unfold commitAndUndelegate2
  exact bind_err (require_false s (by simp))

/-- Same for 3 accounts: any two equal account views are rejected. -/
theorem commit3_rejects_alias (payer a0 a1 a2 magicProg magicCtx : UInt64) (s : SvmState)
    (h : a0 = a1 ∨ a0 = a2 ∨ a1 = a2) :
    commit3 payer a0 a1 a2 magicProg magicCtx s = .err Err.invalidArgument s := by
  unfold commit3
  exact bind_err (require_false s (by rcases h with h | h | h <;> simp [h]))

theorem commitAndUndelegate3_rejects_alias (payer a0 a1 a2 magicProg magicCtx : UInt64) (s : SvmState)
    (h : a0 = a1 ∨ a0 = a2 ∨ a1 = a2) :
    commitAndUndelegate3 payer a0 a1 a2 magicProg magicCtx s = .err Err.invalidArgument s := by
  unfold commitAndUndelegate3
  exact bind_err (require_false s (by rcases h with h | h | h <;> simp [h]))

/-- Delegation rejects a payer that did not sign, before touching memory. -/
theorem delegateExec_rejects_unsigned_payer
    (a : DelegateAccounts) (progId signers data ixLen dataLen : UInt64) (s : SvmState)
    (h0 : s.readU8 a.payer = ABI.nonDupMarker) (h1 : s.readU8 a.pda = ABI.nonDupMarker)
    (h2 : s.readU8 a.ownerProg = ABI.nonDupMarker) (h3 : s.readU8 a.buffer = ABI.nonDupMarker)
    (h4 : s.readU8 a.delRecord = ABI.nonDupMarker) (h5 : s.readU8 a.delMeta = ABI.nonDupMarker)
    (h6 : s.readU8 a.sysProg = ABI.nonDupMarker) (h7 : s.readU8 a.delegationProg = ABI.nonDupMarker)
    (hnosig : s.readU8 (a.payer + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (delegateExec a progId signers data ixLen dataLen) s =
      (Err.missingRequiredSignature, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold delegateExec
  rw [bind_ok (requireNonDup_ok h0), bind_ok (requireNonDup_ok h1), bind_ok (requireNonDup_ok h2),
    bind_ok (requireNonDup_ok h3), bind_ok (requireNonDup_ok h4), bind_ok (requireNonDup_ok h5),
    bind_ok (requireNonDup_ok h6), bind_ok (requireNonDup_ok h7), bind_ok (isSigner_eq a.payer s)]
  simp only [hnosig, bne_self_eq_false]
  exact bind_err (require_false s rfl)

end MagicSVM.Proofs
