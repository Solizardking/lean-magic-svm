/-
  MagicSVM.Seeds
  Static, fixed-arity PDA seed descriptors (`SolSignerSeedC`, 16 bytes each: `[addr, len]`).

  The lean-svm compiler only accepts signer / seed arrays it can bound statically, so every
  arity has its own layout with a literal count, and every seed is checked to be at most
  `MAX_SEED_LEN` (32) bytes.

  - `Seeds.writeN buf …` writes `N` descriptors at `buf` (needs `16 * N` bytes) and returns `buf`,
    ready for `tryFindProgramAddress buf N …`.
  - `Seeds.withBumpN buf bumpPtr …` writes `N` descriptors plus the 1-byte bump seed at `bumpPtr`,
    then a `SolSignerSeedsC` header (`[seeds, N + 1]`) at the fixed offset `buf + 80`, so the
    signer group has the same address for every arity. Needs 96 bytes at `buf`; returns the
    header pointer for `sysInvokeSignedC … signers 1`.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import MagicSVM.Consts

open LeanSVM

namespace MagicSVM.Seeds

@[inline] def put (buf : Ptr) (off p l : UInt64) : SolanaM Unit := do
  SolanaM.require (l <= MAX_SEED_LEN) Err.maxSeedLengthExceeded
  storeU64 buf off p
  storeU64 buf (off + 8) l

@[inline] def write1 (buf : Ptr) (p0 l0 : UInt64) : SolanaM Ptr := do
  put buf 0 p0 l0
  return buf

@[inline] def write2 (buf : Ptr) (p0 l0 p1 l1 : UInt64) : SolanaM Ptr := do
  put buf 0 p0 l0
  put buf 16 p1 l1
  return buf

@[inline] def write3 (buf : Ptr) (p0 l0 p1 l1 p2 l2 : UInt64) : SolanaM Ptr := do
  put buf 0 p0 l0
  put buf 16 p1 l1
  put buf 32 p2 l2
  return buf

@[inline] def write4 (buf : Ptr) (p0 l0 p1 l1 p2 l2 p3 l3 : UInt64) : SolanaM Ptr := do
  put buf 0 p0 l0
  put buf 16 p1 l1
  put buf 32 p2 l2
  put buf 48 p3 l3
  return buf

/-- Append the bump seed at descriptor slot `n` and the signer header at `buf + 80`. -/
@[inline] def addBump (buf bumpPtr : Ptr) (n : UInt64) : SolanaM Ptr := do
  storeU64 buf (16 * n) bumpPtr
  storeU64 buf (16 * n + 8) 1
  storeU64 buf 80 buf
  storeU64 buf 88 (n + 1)
  return buf + 80

@[inline] def withBump1 (buf bumpPtr : Ptr) (p0 l0 : UInt64) : SolanaM Ptr := do
  let _ ← write1 buf p0 l0
  addBump buf bumpPtr 1

@[inline] def withBump2 (buf bumpPtr : Ptr) (p0 l0 p1 l1 : UInt64) : SolanaM Ptr := do
  let _ ← write2 buf p0 l0 p1 l1
  addBump buf bumpPtr 2

@[inline] def withBump3 (buf bumpPtr : Ptr) (p0 l0 p1 l1 p2 l2 : UInt64) : SolanaM Ptr := do
  let _ ← write3 buf p0 l0 p1 l1 p2 l2
  addBump buf bumpPtr 3

@[inline] def withBump4 (buf bumpPtr : Ptr) (p0 l0 p1 l1 p2 l2 p3 l3 : UInt64) : SolanaM Ptr := do
  let _ ← write4 buf p0 l0 p1 l1 p2 l2 p3 l3
  addBump buf bumpPtr 4

end MagicSVM.Seeds
