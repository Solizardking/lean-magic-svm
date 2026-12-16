/-
  MagicSVM.Build — `lake exe magic-build <Module> <Decl> <out.so> [--fast | --require-certified]`

  Compiles a lean-svm entrypoint to an sBPF v3 ELF. Certified compilation (upstream's default
  `compat` mode: certified lowering, validated optimizer passes, refinement of the shipped ELF; not
  `strict` mode's source-bound replay, which both examples fail at the pinned lean-svm) is tried
  first; if it fails, the fast (uncertified) compiler is used and a loud `UNCERTIFIED: <reason>` line is
  printed (exit 0). `--require-certified` makes a certification failure fatal; `--fast` skips
  certification. The module must be built first (`lake build <Module>`); the search path comes
  from `LEAN_PATH`, which `lake exe` sets for every package in the workspace.

  This is the only module that imports the compiler; program modules must not import it.
-/
import Lean
import LeanSVM.Compiler.CertifyDriver

open Lean
open LeanSVM.Compiler

namespace MagicSVM.Build

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

private def usage : String :=
  "usage: magic-build <Module> <EntrypointDecl> <out.so> [--fast | --require-certified]"

private def writeElf (outPath : System.FilePath) (bytes : ByteArray) : IO Unit := do
  if let some p := outPath.parent then IO.FS.createDirAll p
  IO.FS.writeBinFile outPath bytes

def run (args : List String) : IO UInt32 := do
  let (modStr, declStr, outStr, flags) ← match args with
    | m :: d :: o :: rest => pure (m, d, o, rest)
    | _ => IO.eprintln usage; return 2
  let fast := flags.contains "--fast"
  let requireCertified := flags.contains "--require-certified"
  if flags.any (fun f => f != "--fast" && f != "--require-certified") || (fast && requireCertified) then
    IO.eprintln usage
    return 2
  let outPath : System.FilePath := outStr

  initSearchPath (← findSysroot)
  let env ← try
    importModules #[{ module := parseName modStr }] {}
  catch e =>
    IO.eprintln s!"error: cannot import '{modStr}': {e}"
    IO.eprintln s!"hint: run `lake build {modStr}` first"
    return 1
  let declName := parseName declStr

  let reason ← if fast then pure "--fast requested" else
    match compileEntrypointCertified env declName {} with
    | .ok res =>
      writeElf outPath res.elfBytes
      IO.println res.formatCertStats
      IO.println s!"CERTIFIED (compat): {declStr} -> {outStr} ({res.elfBytes.size} bytes)"
      return 0
    | .error err =>
      if requireCertified then
        IO.eprintln s!"certified compile failed ({declStr}): {err}"
        return 1
      pure s!"certified compile failed: {err}"

  match compileEntrypoint env declName {} with
  | .error err =>
    IO.eprintln s!"compile error ({declStr}): {err}"
    return 1
  | .ok res =>
    writeElf outPath res.elfBytes
    IO.println res.formatStats
    IO.println s!"UNCERTIFIED: {declStr} -> {outStr} ({res.elfBytes.size} bytes): {reason}"
    return 0

end MagicSVM.Build

def main (args : List String) : IO UInt32 := MagicSVM.Build.run args
