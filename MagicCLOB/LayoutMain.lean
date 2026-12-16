/-
  `lake exe magic-layout <Module> <Namespace>`: print the layout JSON of the `ClobConfig` instance
  `<Namespace>.config` declared in `<Module>` (build the module first). Example:

    lake exe magic-layout MagicExamples.Clob MagicExamples.Clob.Default > vectors/clob_layout_default.json
-/
import Lean
import MagicCLOB.LayoutJson

open Lean

namespace MagicSVM.Clob.LayoutMain

unsafe def runUnsafe (args : List String) : IO UInt32 := do
  let [modStr, nsStr] := args
    | IO.eprintln "usage: magic-layout <Module> <Namespace>   (reads <Namespace>.config : ClobConfig)"
      return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modStr.toName }] {}
  let decl := nsStr.toName ++ `config
  match env.evalConst ClobConfig {} decl with
  | .ok cfg => IO.print (@layoutText cfg); return 0
  | .error err => IO.eprintln s!"error: cannot evaluate {decl} : ClobConfig: {err}"; return 1

@[implemented_by runUnsafe] opaque run (args : List String) : IO UInt32

end MagicSVM.Clob.LayoutMain

def main (args : List String) : IO UInt32 := MagicSVM.Clob.LayoutMain.run args
