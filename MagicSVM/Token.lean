/-
  MagicSVM.Token
  Base-layer SPL Token custody for program-owned vaults, on upstream lean-svm's `TransferChecked`
  CPIs. Classic SPL Token (`Tokenkeg…`) only: every helper pins the token program and the
  account owner to it, so Token-2022 accounts and programs are rejected.

  A vault is a token account whose token owner is a PDA of the calling program. Validate it once
  with `requireTokenAccount` (when you store its key), then move tokens with `vaultDeposit` (the
  user signs) and `vaultWithdrawSigned` (the PDA `[tag (4 bytes), keySeed (32 bytes), bump]` signs).
  Neither helper validates the vault or the mint: on every call the caller must require the
  passed vault and mint keys to equal the stored ones (and pass the stored decimals).
  Both require the vault to be an SPL Token account (owner and 165-byte length) before reading
  its balance, and re-read it after the CPI: its balance must have moved by exactly `amount`, so
  a self-transfer (source or destination = the vault) fails instead of moving nothing.

  SPL Token account layout (165 bytes): mint @0, owner @32, amount u64 @64, delegate
  `COption<Pubkey>` @72 (u32 tag), state u8 @108 (1 = initialized, 2 = frozen), is_native @109,
  delegated_amount @121, close_authority `COption<Pubkey>` @129.
  Mint layout (82 bytes): decimals u8 @44, is_initialized u8 @45.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import MagicSVM.Consts

open LeanSVM
open LeanSVM.CPI

namespace MagicSVM.Token

abbrev TOKEN_ACCOUNT_LEN : UInt64 := 165
abbrev MINT_LEN : UInt64 := 82

abbrev accOffMint          : UInt64 := 0
abbrev accOffOwner         : UInt64 := 32
abbrev accOffAmount        : UInt64 := 64
abbrev accOffDelegate      : UInt64 := 72
abbrev accOffState         : UInt64 := 108
abbrev accOffCloseAuthority : UInt64 := 129
abbrev mintOffDecimals     : UInt64 := 44
abbrev mintOffInitialized  : UInt64 := 45

/-- `true` iff the 32 bytes at `ptr` are the classic SPL Token program id. -/
@[inline] def isSplTokenKey (ptr : Ptr) : SolanaM Bool :=
  keyEq4 ptr TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3

/-- `acc` is an initialized, unfrozen classic SPL token account (owner program SPL Token,
    165 bytes) of mint `mintPtr`, owned by `ownerPtr`, with no delegate and no close authority.
    Errors: `IllegalOwner` (owner program or token owner), `InvalidAccountData` (everything else). -/
@[noinline] def requireTokenAccount (acc : AccountView) (mintPtr ownerPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (← isSplTokenKey (AccountView.ownerPtr acc)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) == TOKEN_ACCOUNT_LEN) Err.invalidAccountData
  let d := AccountView.dataPtr acc
  SolanaM.require (← pubkeyEq (d + accOffMint) mintPtr) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + accOffOwner) ownerPtr) Err.illegalOwner
  SolanaM.require ((← loadU32 d accOffDelegate) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU8 d accOffState) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 d accOffCloseAuthority) == 0) Err.invalidAccountData

/-- Decimals of `mint`, an initialized classic SPL Token mint (owner SPL Token, 82 bytes). -/
@[noinline] def requireMint (mint : AccountView) : SolanaM UInt8 := do
  SolanaM.require (← isSplTokenKey (AccountView.ownerPtr mint)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mint) == MINT_LEN) Err.invalidAccountData
  SolanaM.require ((← loadU8 (AccountView.dataPtr mint) mintOffInitialized) == 1) Err.invalidAccountData
  loadU8 (AccountView.dataPtr mint) mintOffDecimals

/-- Token balance of `acc`. Only meaningful on an account `requireTokenAccount` accepted. -/
@[inline] def tokenAmount (acc : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr acc) accOffAmount

/-- `acc` is owned by SPL Token and 165 bytes long, so `tokenAmount` reads a real balance. -/
@[inline] def requireTokenAccountShape (acc : AccountView) : SolanaM Unit := do
  SolanaM.require (← isSplTokenKey (AccountView.ownerPtr acc)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) == TOKEN_ACCOUNT_LEN) Err.invalidAccountData

/-- Move `amount` from `src` into `vault` with `TransferChecked`, signed by `user` (the owner or
    delegate of `src`). Requires the vault balance to grow by exactly `amount`. -/
@[noinline] def vaultDeposit (tokenProg src mint vault user : AccountView) (amount : UInt64)
    (decimals : UInt8) : SolanaM Unit := do
  checkTokenProg tokenProg
  requireTokenAccountShape vault
  let expected ← checkedAdd64 (← tokenAmount vault) amount
  tokenTransferChecked tokenProg src mint vault user amount decimals
  SolanaM.require ((← tokenAmount vault) == expected) Err.invalidAccountData

/-- Move `amount` from `vault` to `dst` with `TransferChecked`, signed by the vault authority PDA
    `[tag, keySeed, bump]` (`vaultAuth`). Requires the vault balance to drop by exactly `amount`. -/
@[noinline] def vaultWithdrawSigned (tokenProg vault mint dst vaultAuth : AccountView) (amount : UInt64)
    (decimals : UInt8) (tag : UInt32) (keySeedPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  checkTokenProg tokenProg
  requireTokenAccountShape vault
  let expected ← checkedSub64 (← tokenAmount vault) amount Err.insufficientFunds
  tokenTransferCheckedSigned tokenProg vault mint dst vaultAuth amount decimals tag keySeedPtr bump
  SolanaM.require ((← tokenAmount vault) == expected) Err.invalidAccountData

end MagicSVM.Token
