/-
  MagicSVM.Undelegate
  Base-layer undelegate callback, matching `ephemeral-rollups-pinocchio::instruction::undelegate`.
  The delegation program calls the owner program with
    accounts `[delegated(W), buffer(S), payer(W,S), system]`,
    data     `[196, 28, 41, 206, 48, 37, 51, 167] ++ borsh(Vec<Vec<u8>> seeds)`.

  Checks (same as the Rust SDK): `buffer` signs, is owned by the delegation program and is the
  canonical `["undelegate-buffer", delegated]` PDA; the seeds parse exactly (no trailing bytes);
  the bump comes from `find_program_address(seeds, progId)`. Then `CreateAccount` (rent-exempt,
  `space = buffer.data_len`) is invoked signed by `seeds ++ [bump]` and the buffer data copied in.

  MagicSVM also checks: no duplicate account entries, canonical System program, the derived PDA
  equals `delegated` (the Rust SDK relies on `CreateAccount`'s signer check for this), and
  `space ≤ maxDataLen ≤ 10240` (Solana's per-instruction growth cap).

  Known divergence: the Rust SDK accepts up to 16 seeds; MagicSVM v0.1 accepts 1–3 seeds of at
  most 32 bytes each (static seed descriptors).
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

/-- Recreate `delegated` (whose PDA was derived into `outPda`) from `buffer`, signed by `signers`. -/
@[noinline] def recreateFromBuffer (delegated buffer payer sysProg : AccountView)
    (progId signers outPda : Ptr) (maxDataLen : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr delegated)) Err.invalidSeeds
  let space ← AccountView.dataLen buffer
  SolanaM.require (space <= MAX_DATA_LEN) Err.invalidAccountData
  SolanaM.require (space <= maxDataLen) Err.invalidAccountData
  let lamports ← rentMinimumBalance space
  systemCreateAccountWithSigners sysProg payer delegated lamports space progId signers
  -- `&&& 0x3FFF` is a no-op after the `MAX_DATA_LEN` check; it lets the compiler bound the copy.
  memcpy (AccountView.dataPtr delegated) (AccountView.dataPtr buffer) (space &&& 0x3FFF)

/-- Handle the delegation program's undelegate callback. `cbPtr`/`cbLen`: callback data after the
    8-byte discriminator. `maxDataLen`: largest account this program ever delegates. -/
@[noinline] def processUndelegation (delegated buffer payer sysProg : AccountView)
    (progId cbPtr : Ptr) (cbLen maxDataLen : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup delegated
  AccountView.requireNonDup buffer
  AccountView.requireNonDup payer
  AccountView.requireNonDup sysProg
  SolanaM.require (← AccountView.isSigner buffer) Err.missingRequiredSignature
  SolanaM.require (← isDelegationProgKey (AccountView.ownerPtr buffer)) Err.illegalOwner
  checkSystemProg sysProg

  -- 24 seed bytes ("undelegate-buffer" @0, buffer bump @17, PDA bump @18) + 32 delegation id
  -- + 32 outPda + 48 buffer seeds + 96 PDA seed group
  let work ← stackAlloc 232
  let delProgKey := work + 24
  let outPda     := work + 56
  let bufSeeds   := work + 88
  let pdaSeeds   := work + 136
  storeU64 work 0  UNDEL_BUF_W0
  storeU64 work 8  UNDEL_BUF_W1
  storeU8  work 16 UNDEL_BUF_B16
  storeDelegationProgKey delProgKey
  let _ ← Seeds.write2 bufSeeds work 17 (AccountView.keyPtr delegated) 32
  let rcBuf ← tryFindProgramAddress bufSeeds 2 delProgKey outPda (work + 17)
  SolanaM.require (rcBuf == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr buffer)) Err.invalidSeeds

  -- Borsh `Vec<Vec<u8>>`: u32 count, then (u32 len, bytes) per seed; nothing may trail.
  SolanaM.require (cbLen >= 8) Err.invalidInstructionData
  let numSeeds ← loadU32 cbPtr 0
  SolanaM.require (numSeeds >= 1 && numSeeds <= 3) Err.invalidInstructionData
  let l0 := (← loadU32 cbPtr 4).toUInt64
  SolanaM.require (l0 <= cbLen - 8) Err.invalidInstructionData
  let e0 := 8 + l0
  let bump := work + 18
  let signers ←
    if numSeeds == 1 then
      SolanaM.require (e0 == cbLen) Err.invalidInstructionData
      let seeds ← Seeds.write1 pdaSeeds (cbPtr + 8) l0
      let rc ← tryFindProgramAddress seeds 1 progId outPda bump
      SolanaM.require (rc == 0) Err.invalidSeeds
      Seeds.addBump pdaSeeds bump 1
    else
      SolanaM.require (4 <= cbLen - e0) Err.invalidInstructionData
      let l1 := (← loadU32 cbPtr e0).toUInt64
      SolanaM.require (l1 <= cbLen - e0 - 4) Err.invalidInstructionData
      let e1 := e0 + 4 + l1
      if numSeeds == 2 then
        SolanaM.require (e1 == cbLen) Err.invalidInstructionData
        let seeds ← Seeds.write2 pdaSeeds (cbPtr + 8) l0 (cbPtr + e0 + 4) l1
        let rc ← tryFindProgramAddress seeds 2 progId outPda bump
        SolanaM.require (rc == 0) Err.invalidSeeds
        Seeds.addBump pdaSeeds bump 2
      else
        SolanaM.require (4 <= cbLen - e1) Err.invalidInstructionData
        let l2 := (← loadU32 cbPtr e1).toUInt64
        SolanaM.require (l2 <= cbLen - e1 - 4) Err.invalidInstructionData
        SolanaM.require (e1 + 4 + l2 == cbLen) Err.invalidInstructionData
        let seeds ← Seeds.write3 pdaSeeds (cbPtr + 8) l0 (cbPtr + e0 + 4) l1 (cbPtr + e1 + 4) l2
        let rc ← tryFindProgramAddress seeds 3 progId outPda bump
        SolanaM.require (rc == 0) Err.invalidSeeds
        Seeds.addBump pdaSeeds bump 3
  recreateFromBuffer delegated buffer payer sysProg progId signers outPda maxDataLen

/-- If `ix` is the delegation program's undelegate callback, handle it (accounts start at `a0`,
    `n` accounts total) and return `true`; otherwise return `false` without touching anything.
    Call this first in an entrypoint, then dispatch the program's own instructions. -/
@[inline] def tryHandleUndelegate (n : UInt64) (a0 : AccountView) (ix : ByteSlice) (progId : Ptr)
    (maxDataLen : UInt64) : SolanaM Bool := do
  if ix.len < 8 then return false
  let disc ← loadU64 ix.ptr 0
  if disc != UNDELEGATE_DISC then return false
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let buffer  ← AccountView.nextCursor a0
  let payer   ← AccountView.nextCursor buffer
  let sysProg ← AccountView.nextCursor payer
  processUndelegation a0 buffer payer sysProg progId (ix.ptr + 8) (ix.len - 8) maxDataLen
  return true

end MagicSVM
