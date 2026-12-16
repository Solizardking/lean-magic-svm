/-
  Run by `scripts/check-axioms.sh` (`lake env lean scripts/CheckAxioms.lean`, after `lake build`).
  Prints the axioms of every theorem declared in a `MagicSVM…` or `MagicExamples…` module and
  fails unless all of them are among `propext`, `Classical.choice` and `Quot.sound` (so `sorryAx`
  and `Lean.ofReduceBool` from `native_decide` fail).
-/
import Lean
import MagicSVM
import MagicExamples

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let ours (mod : Name) := [`MagicSVM, `MagicExamples].any (·.isPrefixOf mod)
  let thms := env.constants.map₁.fold (init := #[]) fun acc name info =>
    match info, env.getModuleIdxFor? name with
    | .thmInfo _, some idx => if ours env.header.moduleNames[idx.toNat]! then acc.push name else acc
    | _, _ => acc
  if thms.isEmpty then throwError "no theorems found in MagicSVM / MagicExamples"
  let mut bad := #[]
  for name in thms.qsort Name.lt do
    let axs ← liftCoreM (collectAxioms name)
    IO.println s!"{name}: {axs.toList}"
    let extra := axs.filter (!allowed.contains ·)
    unless extra.isEmpty do bad := bad.push (name, extra)
  IO.println s!"{thms.size} theorems, {bad.size} with disallowed axioms"
  unless bad.isEmpty do throwError "disallowed axioms: {bad.toList}"
