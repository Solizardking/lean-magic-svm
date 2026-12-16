/-
  MagicSVM.Consts
  Canonical MagicBlock program ids (4 little-endian `UInt64` words each), discriminators,
  seed bytes, and the program-id pinning checks.

  Lean CPIs target whatever program account is passed in, so where the Rust SDK hard-codes
  `DELEGATION_PROGRAM_ID`, `MAGIC_PROGRAM_ID`, `MAGIC_CONTEXT_ID` and the System program, MagicSVM
  checks the passed account key instead. These checks are not extra access policy.
-/
import LeanSVM.Runtime
import LeanSVM.Input

open LeanSVM

namespace MagicSVM

/-- `DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh` -/
abbrev DELEGATION_PROG_W0 : UInt64 := 0xc03a57f2e100b7b5
abbrev DELEGATION_PROG_W1 : UInt64 := 0x97cf4a34012206cc
abbrev DELEGATION_PROG_W2 : UInt64 := 0x9819e58ceb0635b8
abbrev DELEGATION_PROG_W3 : UInt64 := 0x3ea78093187e62cc

/-- `Magic11111111111111111111111111111111111111` -/
abbrev MAGIC_PROG_W0 : UInt64 := 0x9570dab024b44505
abbrev MAGIC_PROG_W1 : UInt64 := 0x28d777c3ded6b9ec
abbrev MAGIC_PROG_W2 : UInt64 := 0xd612ea928ee7b691
abbrev MAGIC_PROG_W3 : UInt64 := 0x00000000403abbdf

/-- `MagicContext1111111111111111111111111111111` -/
abbrev MAGIC_CTX_W0 : UInt64 := 0xbf28a5c424b44505
abbrev MAGIC_CTX_W1 : UInt64 := 0x8e8252442f03b45f
abbrev MAGIC_CTX_W2 : UInt64 := 0xf797dcd2c1ab38bb
abbrev MAGIC_CTX_W3 : UInt64 := 0x0000008054948b3f

/-- Delegation program's external undelegate callback discriminator
    `[196, 28, 41, 206, 48, 37, 51, 167]` read as a little-endian `u64`. -/
abbrev UNDELEGATE_DISC : UInt64 := 0xa7332530ce291cc4

/-- `"buffer"` (6 bytes): delegate buffer PDA seed, `["buffer", pda]` under the owner program. -/
abbrev BUF_SEED_W0 : UInt32 := 0x66667562
abbrev BUF_SEED_W1 : UInt16 := 0x7265

/-- `"undelegate-buffer"` (17 bytes): `["undelegate-buffer", delegated]` under the delegation program. -/
abbrev UNDEL_BUF_W0 : UInt64 := 0x6167656c65646e75
abbrev UNDEL_BUF_W1 : UInt64 := 0x65666675622d6574
abbrev UNDEL_BUF_B16 : UInt8 := 0x72

/-- Solana `MAX_SEED_LEN`. -/
abbrev MAX_SEED_LEN : UInt64 := 32

/-- Solana `MAX_PERMITTED_DATA_INCREASE`: the most an account may grow in one instruction.
    The undelegate callback recreates the account from 0 bytes, so this caps delegated data. -/
abbrev MAX_DATA_LEN : UInt64 := 10240

/-- `true` iff the 32 bytes at `ptr` equal the four words `w0..w3`. Outlined once per binary. -/
@[noinline] def keyEq4 (ptr : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a0 ← loadU64 ptr 0
  if a0 != w0 then return false
  let a1 ← loadU64 ptr 8
  if a1 != w1 then return false
  let a2 ← loadU64 ptr 16
  if a2 != w2 then return false
  let a3 ← loadU64 ptr 24
  return a3 == w3

@[inline] def isDelegationProgKey (ptr : Ptr) : SolanaM Bool :=
  keyEq4 ptr DELEGATION_PROG_W0 DELEGATION_PROG_W1 DELEGATION_PROG_W2 DELEGATION_PROG_W3

@[inline] def checkDelegationProg (acc : AccountView) : SolanaM Unit := do
  SolanaM.require (← isDelegationProgKey (AccountView.keyPtr acc)) Err.incorrectProgramId

@[inline] def checkMagicProg (acc : AccountView) : SolanaM Unit := do
  let ok ← keyEq4 (AccountView.keyPtr acc) MAGIC_PROG_W0 MAGIC_PROG_W1 MAGIC_PROG_W2 MAGIC_PROG_W3
  SolanaM.require ok Err.incorrectProgramId

@[inline] def checkMagicContext (acc : AccountView) : SolanaM Unit := do
  let ok ← keyEq4 (AccountView.keyPtr acc) MAGIC_CTX_W0 MAGIC_CTX_W1 MAGIC_CTX_W2 MAGIC_CTX_W3
  SolanaM.require ok Err.invalidAccountData

@[inline] def storeDelegationProgKey (dst : Ptr) : SolanaM Unit := do
  storeU64 dst 0  DELEGATION_PROG_W0
  storeU64 dst 8  DELEGATION_PROG_W1
  storeU64 dst 16 DELEGATION_PROG_W2
  storeU64 dst 24 DELEGATION_PROG_W3

end MagicSVM
