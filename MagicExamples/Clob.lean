/-
  MagicExamples.Clob — two CLOB programs from one library, differing only in `ClobConfig`.

  - `Default`: 8 traders, 16 orders, 6 per trader, tag `"clob"` (1,280-byte market, the
    `lean-clob-er` layout).
  - `Large`: 64 traders, 128 orders, 16 per trader, tag `"clbL"` (9,344-byte market).

  Instances are `scoped`, so each `entrypoint` sees only its own config. The committed layout
  JSON (`lake exe magic-layout MagicExamples.Clob MagicExamples.Clob.<Name>`) is checked below.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import MagicCLOB

open LeanSVM
open MagicSVM.Clob

namespace MagicExamples.Clob.Default

scoped instance config : ClobConfig :=
  { maxTraders := 8, maxOrders := 16, maxOrdersPerTrader := 6, tag := 0x626f6c63 }  -- "clob"

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  dispatch n a0 ix progId

#guard layoutText == include_str "../vectors/clob_layout_default.json"

end MagicExamples.Clob.Default

namespace MagicExamples.Clob.Large

scoped instance config : ClobConfig :=
  { maxTraders := 64, maxOrders := 128, maxOrdersPerTrader := 16, tag := 0x4c626c63 }  -- "clbL"

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  dispatch n a0 ix progId

#guard layoutText == include_str "../vectors/clob_layout_large.json"

end MagicExamples.Clob.Large
