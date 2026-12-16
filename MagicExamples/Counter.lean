/-
  MagicExamples.Counter — minimal MagicBlock Ephemeral Rollup counter built on `MagicSVM`.

  A counter is a PDA of this program derived from 1–4 caller-chosen seeds (each ≤ 32 bytes).
  The seeds are stored in the account so it can be re-signed for delegation.

  Account layout (144 bytes):
    [0..8)     count      u64 LE
    [8]        bump       u8 (canonical bump of the PDA)
    [9]        n_seeds    u8 (1..4)
    [10..14)   seed_len   4 x u8 (entries past n_seeds are unused)
    [14..142)  seeds      4 x 32 bytes (seed i at 14 + 32 * i, first seed_len[i] bytes used)
    [142..144) padding

  Instructions (first byte of data is the opcode; flags: W = writable, S = signer):

  | op | name                | accounts                                                        | data                                                                                   |
  |----|---------------------|-----------------------------------------------------------------|----------------------------------------------------------------------------------------|
  | 0  | Init                | payer(W,S), counter(W), system_program                          | [0, n_seeds u8, seed_len 4 x u8, seeds 4 x 32 bytes] (134 bytes; seed i at 6 + 32 i)  |
  | 1  | Increment           | counter(W)                                                      | [1]                                                                                    |
  | 2  | Delegate            | payer(W,S), counter(W), owner_program, buffer(W),               | [2, commit_frequency_ms u32 LE, has_validator u8 (0/1), validator 32 bytes if 1]      |
  |    |                     | delegation_record(W), delegation_metadata(W), system_program,   |                                                                                        |
  |    |                     | delegation_program                                              |                                                                                        |
  | 3  | Commit              | payer(S), magic_program, magic_context(W), counter_1..k(W)      | [3]   (k = 1..3 counters, one ScheduleIntentBundle commit)                            |
  | 4  | CommitAndUndelegate | payer(S), magic_program, magic_context(W), counter_1..k(W)      | [4]   (k = 1..3)                                                                       |
  | —  | Undelegate callback | counter(W), buffer(S), payer(W,S), system_program               | [196, 28, 41, 206, 48, 37, 51, 167] ++ borsh(Vec<Vec<u8>> seeds)  (sent by the        |
  |    |                     |                                                                 | delegation program)                                                                    |

  - Init derives `find_program_address(seeds, program_id)`; the counter key must match. It fails if
    the counter already has data. It tolerates lamports pre-funded at the counter address.
  - Increment adds 1 (checked). It needs only the counter: on the ER the counter is delegated;
    on the base layer it must not be (the delegation program owns it then).
  - Delegate needs any signing payer (same as the Rust SDK); `buffer` = PDA `["buffer", counter]`
    of this program, `delegation_record` / `delegation_metadata` = the delegation program's PDAs
    for the counter. `commit_frequency_ms = 0xFFFFFFFF` means "no periodic commits".
  - Commit / CommitAndUndelegate run on the ER; any signing payer may call them.
  - The undelegate callback accepts 1–3 seeds, so a counter with 4 seeds can be delegated but its
    undelegation is rejected (MagicSVM v0.1 limit).

  Errors are Solana `ProgramError` codes (`LeanSVM.Err`): e.g. `InvalidInstructionData` for a bad
  opcode or short data, `NotEnoughAccountKeys`, `MissingRequiredSignature`, `IllegalOwner`,
  `InvalidSeeds`, `AccountAlreadyInitialized`, `IncorrectProgramId`, `InvalidAccountData`.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import MagicSVM.Seeds
import MagicSVM.System
import MagicSVM.Delegate
import MagicSVM.Intent
import MagicSVM.Undelegate

open LeanSVM
open LeanSVM.CPI
open MagicSVM

namespace MagicExamples.Counter

abbrev COUNTER_SIZE : UInt64 := 144
abbrev OFF_BUMP : UInt64 := 8
abbrev OFF_SEEDS : UInt64 := 9   -- n_seeds, seed_len[4], seeds[4][32]: 133 bytes
abbrev SEEDS_BLOB : UInt64 := 133

/-- Require `counter` to be a non-duplicate, writable, initialized counter of this program. -/
@[noinline] def checkCounter (counter : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup counter
  SolanaM.require (← AccountView.isWritable counter) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr counter) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen counter) == COUNTER_SIZE) Err.invalidAccountData

/-- `op = 0`. `blob` points at `[n_seeds, seed_len[4], seeds[4][32]]`. -/
@[noinline] def init (a0 : AccountView) (progId blob : Ptr) : SolanaM Unit := do
  let payer   := a0
  let counter ← AccountView.nextCursor payer
  let sysProg ← AccountView.nextCursor counter
  AccountView.requireNonDup payer
  AccountView.requireNonDup counter
  AccountView.requireNonDup sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable counter) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require ((← AccountView.dataLen counter) == 0) Err.accountAlreadyInitialized

  -- 96 seed group + 8 bump + 32 outPda
  let buf ← stackAlloc 136
  let bump := buf + 96
  let outPda := buf + 104
  let n ← loadU8 blob 0
  let len (i : UInt64) : SolanaM UInt64 := do return (← loadU8 blob (1 + i)).toUInt64
  let seed (i : UInt64) : Ptr := blob + 5 + 32 * i
  let signers ←
    if n == 1 then
      let s ← Seeds.write1 buf (seed 0) (← len 0)
      SolanaM.require ((← tryFindProgramAddress s 1 progId outPda bump) == 0) Err.invalidSeeds
      Seeds.addBump buf bump 1
    else if n == 2 then
      let s ← Seeds.write2 buf (seed 0) (← len 0) (seed 1) (← len 1)
      SolanaM.require ((← tryFindProgramAddress s 2 progId outPda bump) == 0) Err.invalidSeeds
      Seeds.addBump buf bump 2
    else if n == 3 then
      let s ← Seeds.write3 buf (seed 0) (← len 0) (seed 1) (← len 1) (seed 2) (← len 2)
      SolanaM.require ((← tryFindProgramAddress s 3 progId outPda bump) == 0) Err.invalidSeeds
      Seeds.addBump buf bump 3
    else if n == 4 then
      let s ← Seeds.write4 buf (seed 0) (← len 0) (seed 1) (← len 1) (seed 2) (← len 2) (seed 3) (← len 3)
      SolanaM.require ((← tryFindProgramAddress s 4 progId outPda bump) == 0) Err.invalidSeeds
      Seeds.addBump buf bump 4
    else
      SolanaM.fail Err.invalidInstructionData
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr counter)) Err.invalidSeeds

  createPdaWithSigners sysProg payer counter COUNTER_SIZE progId signers
  memcpy (AccountView.dataPtr counter + OFF_SEEDS) blob SEEDS_BLOB
  AccountView.writeDataU8 counter OFF_BUMP (← loadU8 bump 0)

/-- `op = 1`. -/
@[noinline] def increment (counter : AccountView) (progId : Ptr) : SolanaM Unit := do
  checkCounter counter progId
  let c ← AccountView.readDataU64 counter 0
  AccountView.writeDataU64 counter 0 (← checkedAdd64 c 1)

/-- `op = 2`. `ixPtr`/`ixLen`: full instruction data. -/
@[noinline] def delegate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 6) Err.invalidInstructionData
  let a ← DelegateAccounts.parse a0
  checkCounter a.pda progId
  let cfm ← loadU32 ixPtr 1
  let hasVal ← loadU8 ixPtr 5
  SolanaM.require (hasVal <= 1) Err.invalidInstructionData
  let valPtr : Ptr ←
    if hasVal == 0 then pure 0
    else
      SolanaM.require (ixLen >= 38) Err.invalidInstructionData
      pure (ixPtr + 6)
  -- The counter's data is zeroed during delegation: copy bump + seeds to the stack first.
  let saved ← stackAlloc 136
  memcpy saved (AccountView.dataPtr a.pda + OFF_BUMP) 134
  let bump ← loadU8 saved 0
  let n ← loadU8 saved 1
  let len (i : UInt64) : SolanaM UInt64 := do return (← loadU8 saved (2 + i)).toUInt64
  let seed (i : UInt64) : Ptr := saved + 6 + 32 * i
  if n == 1 then
    delegate1 a progId (seed 0) (← len 0) bump COUNTER_SIZE cfm valPtr
  else if n == 2 then
    delegate2 a progId (seed 0) (← len 0) (seed 1) (← len 1) bump COUNTER_SIZE cfm valPtr
  else if n == 3 then
    delegate3 a progId (seed 0) (← len 0) (seed 1) (← len 1) (seed 2) (← len 2) bump COUNTER_SIZE cfm valPtr
  else
    delegate4 a progId (seed 0) (← len 0) (seed 1) (← len 1) (seed 2) (← len 2) (seed 3) (← len 3)
      bump COUNTER_SIZE cfm valPtr

/-- `op = 3` / `op = 4`: accounts `[payer, magicProg, magicCtx, counter_1..k]`, `k = n - 3`. -/
@[noinline] def commit (n : UInt64) (a0 : AccountView) (undelegate : Bool) : SolanaM Unit := do
  let payer     := a0
  let magicProg ← AccountView.nextCursor payer
  let magicCtx  ← AccountView.nextCursor magicProg
  let c0 ← AccountView.nextCursor magicCtx
  if n == 4 then
    if undelegate then commitAndUndelegate1 payer c0 magicProg magicCtx
    else commit1 payer c0 magicProg magicCtx
  else
    let c1 ← AccountView.nextCursor c0
    if n == 5 then
      if undelegate then commitAndUndelegate2 payer c0 c1 magicProg magicCtx
      else commit2 payer c0 c1 magicProg magicCtx
    else
      SolanaM.require (n == 6) Err.invalidArgument
      let c2 ← AccountView.nextCursor c1
      if undelegate then commitAndUndelegate3 payer c0 c1 c2 magicProg magicCtx
      else commit3 payer c0 c1 c2 magicProg magicCtx

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  if (← tryHandleUndelegate n a0 ix progId COUNTER_SIZE) then return ()
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    SolanaM.require (ix.len >= 1 + 133) Err.invalidInstructionData
    init a0 progId (ix.ptr + 1)
  else if op == 1 then
    SolanaM.require (n >= 1) Err.notEnoughAccountKeys
    increment a0 progId
  else if op == 2 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    delegate a0 progId ix.ptr ix.len
  else if op == 3 || op == 4 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    commit n a0 (op == 4)
  else
    SolanaM.fail Err.invalidInstructionData

end MagicExamples.Counter
