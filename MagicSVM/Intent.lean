/-
  MagicSVM.Intent
  Commit / commit-and-undelegate delegated accounts from the ER via
  `MagicBlockInstruction::ScheduleIntentBundle` (bincode variant 11), matching
  `ephemeral-rollups-pinocchio::intent_bundle` with no actions:

  - accounts: `[payer(signer, writable as passed), magicContext, acc_1 … acc_n]`
    (flags of everything but the payer's signer bit are copied from the passed accounts)
  - commit:            `[11u32][1u8 commit=Some][0u32 Standalone][n u64][2 … n+1][0u8][0u8][0u8][0u64]`
  - commit+undelegate: `[11u32][0u8][1u8 Some][0u32 Standalone][n u64][2 … n+1][0u32 Standalone][0u8][0u8][0u64]`

  Access rules equal the Rust SDK: `payer` must sign; ownership and delegation of the committed
  accounts are enforced by the Magic program. MagicSVM also rejects duplicate account entries,
  the same `AccountView` passed twice to `commitN` / `commitAndUndelegateN`, including as the
  payer or Magic context (`InvalidArgument`; the Rust SDK deduplicates instead) and non-canonical Magic program / Magic context accounts.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import MagicSVM.Consts

open LeanSVM
open LeanSVM.CPI

namespace MagicSVM

/-- Slot `i` of the intent bundle: meta + info for `accs[i]` and its index byte `2 + i`. The
    account must not be the payer's or the Magic context's view. -/
@[inline] def intentAccount (payer magicCtx accs n metas infos data o i : UInt64) : SolanaM Unit := do
  if i < n then
    let acc ← loadU64 accs (8 * i)
    AccountView.requireNonDup acc
    SolanaM.require (acc != payer && acc != magicCtx) Err.invalidArgument
    writeMeta (metas + 32 + 16 * i) acc (← rawLoadU8 (acc + ABI.accIsWritableOffset))
      (← rawLoadU8 (acc + ABI.accIsSignerOffset))
    writeAccountInfo (infos + 112 + 56 * i) acc
    storeU8 data (o + 12 + i) (2 + i).toUInt8

/-- Shared outlined `ScheduleIntentBundle` CPI for `n ∈ [1, 3]` accounts stored as an array of
    `AccountView`s at `accs` (caller's 24-byte stack buffer: the compiler bounds all 3 slots). -/
@[noinline] def scheduleIntentBundle (payer magicProg magicCtx : AccountView) (accs n : UInt64)
    (undelegate : Bool) : SolanaM Unit := do
  SolanaM.require (n >= 1 && n <= 3) Err.invalidArgument
  AccountView.requireNonDup payer
  AccountView.requireNonDup magicProg
  AccountView.requireNonDup magicCtx
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  checkMagicProg magicProg
  checkMagicContext magicCtx

  -- 40 ix + 80 metas (5 x 16) + 280 infos (5 x 56) + 40 data
  let buf ← stackAlloc 440
  let metas := buf + 40
  let infos := buf + 120
  let data  := buf + 400
  writeMeta metas payer (← rawLoadU8 (payer + ABI.accIsWritableOffset)) 1
  writeMeta (metas + 16) magicCtx (← rawLoadU8 (magicCtx + ABI.accIsWritableOffset))
    (← rawLoadU8 (magicCtx + ABI.accIsSignerOffset))
  writeAccountInfo infos payer
  writeAccountInfo (infos + 56) magicCtx

  storeU32 data 0 11
  let o : UInt64 ←
    if undelegate then
      storeU8 data 4 0 -- commit: None
      storeU8 data 5 1 -- commit_and_undelegate: Some
      pure 6
    else
      storeU8 data 4 1 -- commit: Some
      pure 5
  storeU32 data o 0 -- CommitTypeArgs::Standalone
  storeU64 data (o + 4) n
  intentAccount payer magicCtx accs n metas infos data o 0
  intentAccount payer magicCtx accs n metas infos data o 1
  intentAccount payer magicCtx accs n metas infos data o 2
  let o := o + 12 + n
  let o : UInt64 ←
    if undelegate then
      storeU32 data o 0 -- UndelegateTypeArgs::Standalone
      pure (o + 4)
    else
      storeU8 data o 0 -- commit_and_undelegate: None
      pure (o + 1)
  storeU8 data o 0        -- commit_finalize: None
  storeU8 data (o + 1) 0  -- commit_finalize_and_undelegate: None
  storeU64 data (o + 2) 0 -- standalone_actions: []
  writeInstruction buf (AccountView.keyPtr magicProg) metas (2 + n) data (o + 10)
  let rc ← sysInvokeSignedC buf infos (2 + n) 0 0
  SolanaM.require (rc == 0) rc

@[noinline] def commit1 (payer a0 magicProg magicCtx : AccountView) : SolanaM Unit := do
  let accs ← stackAlloc 24
  storeU64 accs 0 a0
  scheduleIntentBundle payer magicProg magicCtx accs 1 false

@[noinline] def commit2 (payer a0 a1 magicProg magicCtx : AccountView) : SolanaM Unit := do
  SolanaM.require (a0 != a1) Err.invalidArgument
  let accs ← stackAlloc 24
  storeU64 accs 0 a0
  storeU64 accs 8 a1
  scheduleIntentBundle payer magicProg magicCtx accs 2 false

@[noinline] def commit3 (payer a0 a1 a2 magicProg magicCtx : AccountView) : SolanaM Unit := do
  SolanaM.require (a0 != a1 && a0 != a2 && a1 != a2) Err.invalidArgument
  let accs ← stackAlloc 24
  storeU64 accs 0 a0
  storeU64 accs 8 a1
  storeU64 accs 16 a2
  scheduleIntentBundle payer magicProg magicCtx accs 3 false

@[noinline] def commitAndUndelegate1 (payer a0 magicProg magicCtx : AccountView) : SolanaM Unit := do
  let accs ← stackAlloc 24
  storeU64 accs 0 a0
  scheduleIntentBundle payer magicProg magicCtx accs 1 true

@[noinline] def commitAndUndelegate2 (payer a0 a1 magicProg magicCtx : AccountView) : SolanaM Unit := do
  SolanaM.require (a0 != a1) Err.invalidArgument
  let accs ← stackAlloc 24
  storeU64 accs 0 a0
  storeU64 accs 8 a1
  scheduleIntentBundle payer magicProg magicCtx accs 2 true

@[noinline] def commitAndUndelegate3 (payer a0 a1 a2 magicProg magicCtx : AccountView) :
    SolanaM Unit := do
  SolanaM.require (a0 != a1 && a0 != a2 && a1 != a2) Err.invalidArgument
  let accs ← stackAlloc 24
  storeU64 accs 0 a0
  storeU64 accs 8 a1
  storeU64 accs 16 a2
  scheduleIntentBundle payer magicProg magicCtx accs 3 true

end MagicSVM
