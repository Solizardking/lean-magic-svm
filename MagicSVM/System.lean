/-
  MagicSVM.System
  Rent, PDA-signed System program CPIs, and PDA closing.

  Every `…WithSigners` helper takes a `SolSignerSeedsC` pointer built by `Seeds.withBumpN`.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.Math
import LeanSVM.CPI
import MagicSVM.Consts

open LeanSVM
open LeanSVM.CPI

namespace MagicSVM

/-- `base * threshold` for a positive IEEE-754 `f64` exemption threshold in `[1, 256)`, computed
    exactly from its 53-bit significand (no floating point). Kept as its own function so
    `rentMinimumBalance` has one straight-line path (lean-svm#54). -/
@[noinline] def rentScaled (base thresholdBits : UInt64) : SolanaM UInt64 := do
  let signBit := thresholdBits >>> 63
  let expBits := (thresholdBits >>> 52) &&& 0x7FF
  let frac    := thresholdBits &&& 0xFFFFFFFFFFFFF
  SolanaM.require (signBit == 0 && expBits >= 1023 && expBits <= 1030) Err.unsupportedSysvar
  let mant  := ((1 : UInt64) <<< 52) ||| frac
  let shift := expBits - 1023
  LeanSVM.Math.mulDiv64 base mant ((1 : UInt64) <<< (52 - shift))

/-- Rent-exempt minimum balance for `space` bytes (`Rent::minimum_balance`), from the Rent sysvar. -/
@[noinline] def rentMinimumBalance (space : UInt64) : SolanaM UInt64 := do
  let rentBuf ← stackAlloc 24
  let rc ← getRent rentBuf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let lamportsPerByteYear ← loadU64 rentBuf 0
  let thresholdBits ← loadU64 rentBuf 8
  let totalBytes ← checkedAdd64 space 128
  let base ← checkedMul64 totalBytes lamportsPerByteYear
  rentScaled base thresholdBits

/-- `SystemProgram::CreateAccount` (opcode 0) from `fromAcc` to PDA `toAcc`, signed by `signers`. -/
@[noinline] def systemCreateAccountWithSigners (sysProg fromAcc toAcc : AccountView)
    (lamports space : UInt64) (ownerKeyPtr signers : Ptr) : SolanaM Unit := do
  -- 40 ix + 32 metas + 112 infos + 56 data
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 0
  storeU64 data 4 lamports
  storeU64 data 12 space
  pubkeyCopy (data + 20) ownerKeyPtr
  writeMeta metas        fromAcc 1 1
  writeMeta (metas + 16) toAcc   1 1
  writeAccountInfo infos        fromAcc
  writeAccountInfo (infos + 56) toAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
  let rc ← sysInvokeSignedC buf infos 2 signers 1
  SolanaM.require (rc == 0) rc

/-- `SystemProgram::Allocate` (opcode 8) of `space` bytes for PDA `pda`, signed by `signers`. -/
@[noinline] def systemAllocateWithSigners (sysProg pda : AccountView)
    (space : UInt64) (signers : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pda 1 1
  writeAccountInfo infos pda
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf infos 1 signers 1
  SolanaM.require (rc == 0) rc

/-- `SystemProgram::Assign` (opcode 1) of PDA `pda` to `ownerKeyPtr`, signed by `signers`. -/
@[noinline] def systemAssignWithSigners (sysProg pda : AccountView)
    (ownerKeyPtr signers : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 152
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 1
  pubkeyCopy (data + 4) ownerKeyPtr
  writeMeta metas pda 1 1
  writeAccountInfo infos pda
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf infos 1 signers 1
  SolanaM.require (rc == 0) rc

/-- Create PDA `pda` with `space` bytes owned by `ownerKeyPtr`: top up to rent exemption from
    `payer`, then `Allocate` + `Assign` signed by `signers`. Unlike `CreateAccount`, this succeeds
    when someone pre-funded the PDA address with lamports. -/
@[noinline] def createPdaWithSigners (sysProg payer pda : AccountView)
    (space : UInt64) (ownerKeyPtr signers : Ptr) : SolanaM Unit := do
  let needed ← rentMinimumBalance space
  let cur ← AccountView.lamports pda
  if cur < needed then
    systemTransfer sysProg payer pda (needed - cur)
  systemAllocateWithSigners sysProg pda space signers
  systemAssignWithSigners sysProg pda ownerKeyPtr signers

/-- Close a program-owned account to `payer`: zero its data, move all lamports to `payer`,
    resize to 0 and hand it back to the System program (`close_pda_acc`). -/
@[noinline] def closePdaToPayer (payer pda : AccountView) : SolanaM Unit := do
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr payer) (AccountView.keyPtr pda))) Err.invalidArgument
  let dlen ← AccountView.dataLen pda
  SolanaM.require (dlen <= MAX_DATA_LEN) Err.invalidAccountData
  if dlen > 0 then
    memset (AccountView.dataPtr pda) 0 dlen
  let total ← checkedAdd64 (← AccountView.lamports payer) (← AccountView.lamports pda)
  AccountView.setLamports payer total
  AccountView.setLamports pda 0
  rawStoreU64 (pda + ABI.accDataLenOffset) 0
  zeroWords (AccountView.ownerPtr pda) 0 4

end MagicSVM
