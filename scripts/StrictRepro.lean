/-
  Repro for the strict-mode certification failure at the pinned lean-svm (issue #1).
  Usage: `lake build MagicExamples && lake env lean scripts/StrictRepro.lean`
  Runs lean-svm's strict pipeline stage by stage on each example entrypoint and prints the first
  rejected stage, so the failure can be minimized and reported upstream.
-/
import Lean
import LeanSVM.Compiler.CertifyDriver
import MagicExamples

open Lean Elab Command LeanSVM.Compiler

def diagnose (entry : Name) : CommandElabM Unit := do
  let env ← getEnv
  IO.println s!"== {entry}"
  match compileEntrypointCertifiedStrict env entry {} with
  | .ok r => IO.println s!"strict: CERTIFIED ({r.elfBytes.size} bytes)"
  | .error e => IO.println s!"strict: FAILED: {e}"
  match diagnoseStrictExtract env entry with
  | .error e => IO.println s!"stage extract: {repr e}"
  | .ok (m, ro) =>
    IO.println "stage extract: ok"
    match compileEntrypointCertified env entry {} with
    | .error e => IO.println s!"compat: FAILED: {e}"
    | .ok r =>
      match diagnoseStrictReplay entry r.rawProg m ro with
      | .ok _ => IO.println "stage replay: ok"
      | .error e => IO.println s!"stage replay: {repr e}"

#eval show CommandElabM Unit from do
  diagnose `MagicExamples.Counter.entrypoint
  diagnose `MagicExamples.Vault.entrypoint
