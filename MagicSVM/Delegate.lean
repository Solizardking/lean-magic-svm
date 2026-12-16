/-
  MagicSVM.Delegate
  Delegate a program-owned PDA to the MagicBlock delegation program (base layer), matching
  `ephemeral-rollups-pinocchio::instruction::delegate_account`:

  1. Create the buffer PDA `["buffer", pda]` under the owner program (`Allocate` + `Assign`,
     PDA-signed) and copy the PDA's data into it, then zero the PDA's data.
  2. Hand the PDA to the System program in place, then `Assign` it to the delegation program,
     signed by the PDA's own seeds + bump.
  3. CPI `Delegate` (discriminator `0u64`, Borsh `DelegateArgs { commit_frequency_ms, seeds,
     validator }`) with metas `[payer(W,S), pda(W,S), ownerProg, buffer(W), delRecord(W),
     delMeta(W), system]`.
  4. Close the buffer back to `payer`.

  Access rules equal the Rust SDK: only `payer` must sign. MagicSVM also checks things the
  Rust SDK gets from hard-coded ids or the runtime: no duplicate account entries, `ownerProg` is
  this program, the PDA is owned by this program and writable, and the System / delegation
  program accounts are the canonical ones.

  Seed bytes must not live inside the delegated account's data (it is zeroed before the
  `Assign`); copy them to the stack first.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import MagicSVM.Consts
import MagicSVM.Seeds
import MagicSVM.System

open LeanSVM
open LeanSVM.CPI

namespace MagicSVM

/-- Accounts of a delegate instruction, in the order the Rust SDK expects plus the delegation
    program (needed because Lean CPIs go to the passed program account). -/
structure DelegateAccounts where
  payer : AccountView
  pda : AccountView
  ownerProg : AccountView
  buffer : AccountView
  delRecord : AccountView
  delMeta : AccountView
  sysProg : AccountView
  delegationProg : AccountView

/-- Read 8 consecutive accounts starting at `a0` as `DelegateAccounts` (caller checks `n ≥ 8`). -/
@[inline] def DelegateAccounts.parse (a0 : AccountView) : SolanaM DelegateAccounts := do
  let pda            ← AccountView.nextCursor a0
  let ownerProg      ← AccountView.nextCursor pda
  let buffer         ← AccountView.nextCursor ownerProg
  let delRecord      ← AccountView.nextCursor buffer
  let delMeta        ← AccountView.nextCursor delRecord
  let sysProg        ← AccountView.nextCursor delMeta
  let delegationProg ← AccountView.nextCursor sysProg
  return { payer := a0, pda, ownerProg, buffer, delRecord, delMeta, sysProg, delegationProg }

/-- Size of the per-arity scratch: signer group (96) + bump (8) + Delegate data (≤ 193). -/
abbrev DELEGATE_SCRATCH : UInt64 := 304
abbrev DELEGATE_DATA_OFF : UInt64 := 104

/-- Borsh seed `(u32 len, bytes)` at `data + off`; returns the next offset.

    Offsets are built as `off + (l + 4)` and `o + vlen` (never `(x + c1) + c2`): lean-svm's
    optimizer folds constant add chains in a way its own forwardOpt validator rejects, which
    breaks certified compilation. -/
@[inline] def writeSeed (data off p l : UInt64) : SolanaM UInt64 := do
  storeU32 data off l.toUInt32
  memcpy (data + off + 4) p l
  return off + (l + 4)

/-- Delegate data header: `0u64` discriminator, `commit_frequency_ms`, seed count. -/
@[inline] def writeDelegateHeader (data : Ptr) (commitFrequencyMs : UInt32) (n : UInt32) : SolanaM Unit := do
  storeU64 data 0 0
  storeU32 data 8 commitFrequencyMs
  storeU32 data 12 n

/-- Borsh `Option<Pubkey>` validator at `data + off`; returns the total data length. -/
@[inline] def writeValidator (data off validatorPtr : UInt64) : SolanaM UInt64 := do
  let vlen : UInt64 ←
    if validatorPtr == 0 then
      storeU8 data off 0
      pure 1
    else
      storeU8 data off 1
      pubkeyCopy (data + off + 1) validatorPtr
      pure 33
  return off + vlen

/-- Shared delegate body. `signers`: the PDA's signer group; `data`/`ixLen`: serialized
    `Delegate` instruction data; `dataLen`: expected length of the PDA's data. -/
@[noinline] def delegateExec (a : DelegateAccounts) (progId signers data ixLen dataLen : UInt64) :
    SolanaM Unit := do
  AccountView.requireNonDup a.payer
  AccountView.requireNonDup a.pda
  AccountView.requireNonDup a.ownerProg
  AccountView.requireNonDup a.buffer
  AccountView.requireNonDup a.delRecord
  AccountView.requireNonDup a.delMeta
  AccountView.requireNonDup a.sysProg
  AccountView.requireNonDup a.delegationProg
  SolanaM.require (← AccountView.isSigner a.payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable a.pda) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a.ownerProg) progId) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a.pda) progId) Err.illegalOwner
  checkSystemProg a.sysProg
  checkDelegationProg a.delegationProg
  SolanaM.require (dataLen <= MAX_DATA_LEN) Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen a.pda) == dataLen) Err.invalidAccountData

  -- 1. Buffer PDA `["buffer", pda]` under the owner program.
  -- 8 "buffer"+bump, 32 outPda, 96 seed group
  let sbuf ← stackAlloc 136
  let outPda  := sbuf + 8
  let bufSeeds := sbuf + 40
  storeU32 sbuf 0 BUF_SEED_W0
  storeU16 sbuf 4 BUF_SEED_W1
  let _ ← Seeds.write2 bufSeeds sbuf 6 (AccountView.keyPtr a.pda) 32
  let rc ← tryFindProgramAddress bufSeeds 2 progId outPda (sbuf + 6)
  SolanaM.require (rc == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr a.buffer)) Err.invalidSeeds
  let bufSigners ← Seeds.addBump bufSeeds (sbuf + 6) 2
  systemAllocateWithSigners a.sysProg a.buffer dataLen bufSigners
  systemAssignWithSigners a.sysProg a.buffer progId bufSigners
  -- `&&& 0x3FFF` is a no-op after the `MAX_DATA_LEN` check; it lets the compiler bound the copy.
  memcpy (AccountView.dataPtr a.buffer) (AccountView.dataPtr a.pda) (dataLen &&& 0x3FFF)
  memset (AccountView.dataPtr a.pda) 0 (dataLen &&& 0x3FFF)

  -- 2. PDA -> System (in place) -> delegation program (PDA-signed `Assign`).
  zeroWords (AccountView.ownerPtr a.pda) 0 4
  systemAssignWithSigners a.sysProg a.pda (AccountView.keyPtr a.delegationProg) signers

  -- 3. `Delegate` CPI: 40 ix + 112 metas + 392 infos
  let buf ← stackAlloc 544
  let metas := buf + 40
  let infos := buf + 152
  writeMeta metas         a.payer     1 1
  writeMeta (metas + 16)  a.pda       1 1
  writeMeta (metas + 32)  a.ownerProg 0 0
  writeMeta (metas + 48)  a.buffer    1 0
  writeMeta (metas + 64)  a.delRecord 1 0
  writeMeta (metas + 80)  a.delMeta   1 0
  writeMeta (metas + 96)  a.sysProg   0 0
  writeAccountInfo infos         a.payer
  writeAccountInfo (infos + 56)  a.pda
  writeAccountInfo (infos + 112) a.ownerProg
  writeAccountInfo (infos + 168) a.buffer
  writeAccountInfo (infos + 224) a.delRecord
  writeAccountInfo (infos + 280) a.delMeta
  writeAccountInfo (infos + 336) a.sysProg
  writeInstruction buf (AccountView.keyPtr a.delegationProg) metas 7 data ixLen
  let rc ← sysInvokeSignedC buf infos 7 signers 1
  SolanaM.require (rc == 0) rc

  -- 4. Close the buffer to the payer.
  closePdaToPayer a.payer a.buffer

/-- Delegate a 1-seed PDA `[s0]` (+ `bump`). `dataLen` must equal the PDA's data length.
    `validatorPtr = 0` means `validator: None`. -/
@[noinline] def delegate1 (a : DelegateAccounts) (progId : Ptr) (p0 l0 : UInt64) (bump : UInt8)
    (dataLen : UInt64) (commitFrequencyMs : UInt32 := 0xFFFFFFFF) (validatorPtr : Ptr := 0) :
    SolanaM Unit := do
  let buf ← stackAlloc DELEGATE_SCRATCH
  storeU8 buf 96 bump
  let signers ← Seeds.withBump1 buf (buf + 96) p0 l0
  let data := buf + DELEGATE_DATA_OFF
  writeDelegateHeader data commitFrequencyMs 1
  let o ← writeSeed data 16 p0 l0
  let len ← writeValidator data o validatorPtr
  delegateExec a progId signers data len dataLen

/-- Delegate a 2-seed PDA `[s0, s1]` (+ `bump`). See `delegate1`. -/
@[noinline] def delegate2 (a : DelegateAccounts) (progId : Ptr) (p0 l0 p1 l1 : UInt64) (bump : UInt8)
    (dataLen : UInt64) (commitFrequencyMs : UInt32 := 0xFFFFFFFF) (validatorPtr : Ptr := 0) :
    SolanaM Unit := do
  let buf ← stackAlloc DELEGATE_SCRATCH
  storeU8 buf 96 bump
  let signers ← Seeds.withBump2 buf (buf + 96) p0 l0 p1 l1
  let data := buf + DELEGATE_DATA_OFF
  writeDelegateHeader data commitFrequencyMs 2
  let o ← writeSeed data 16 p0 l0
  let o ← writeSeed data o p1 l1
  let len ← writeValidator data o validatorPtr
  delegateExec a progId signers data len dataLen

/-- Delegate a 3-seed PDA `[s0, s1, s2]` (+ `bump`). See `delegate1`. -/
@[noinline] def delegate3 (a : DelegateAccounts) (progId : Ptr) (p0 l0 p1 l1 p2 l2 : UInt64)
    (bump : UInt8) (dataLen : UInt64) (commitFrequencyMs : UInt32 := 0xFFFFFFFF)
    (validatorPtr : Ptr := 0) : SolanaM Unit := do
  let buf ← stackAlloc DELEGATE_SCRATCH
  storeU8 buf 96 bump
  let signers ← Seeds.withBump3 buf (buf + 96) p0 l0 p1 l1 p2 l2
  let data := buf + DELEGATE_DATA_OFF
  writeDelegateHeader data commitFrequencyMs 3
  let o ← writeSeed data 16 p0 l0
  let o ← writeSeed data o p1 l1
  let o ← writeSeed data o p2 l2
  let len ← writeValidator data o validatorPtr
  delegateExec a progId signers data len dataLen

/-- Delegate a 4-seed PDA `[s0, s1, s2, s3]` (+ `bump`). See `delegate1`. Note the undelegate
    callback supports 1–3 seeds in v0.1, so a 4-seed PDA cannot be undelegated yet. -/
@[noinline] def delegate4 (a : DelegateAccounts) (progId : Ptr) (p0 l0 p1 l1 p2 l2 p3 l3 : UInt64)
    (bump : UInt8) (dataLen : UInt64) (commitFrequencyMs : UInt32 := 0xFFFFFFFF)
    (validatorPtr : Ptr := 0) : SolanaM Unit := do
  let buf ← stackAlloc DELEGATE_SCRATCH
  storeU8 buf 96 bump
  let signers ← Seeds.withBump4 buf (buf + 96) p0 l0 p1 l1 p2 l2 p3 l3
  let data := buf + DELEGATE_DATA_OFF
  writeDelegateHeader data commitFrequencyMs 4
  let o ← writeSeed data 16 p0 l0
  let o ← writeSeed data o p1 l1
  let o ← writeSeed data o p2 l2
  let o ← writeSeed data o p3 l3
  let len ← writeValidator data o validatorPtr
  delegateExec a progId signers data len dataLen

end MagicSVM
