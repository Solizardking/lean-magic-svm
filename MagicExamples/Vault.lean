/-
  MagicExamples.Vault — minimal ER-aware SPL token custody on `MagicSVM` and `MagicSVM.Token`.

  One vault per (mint, ER validator). Tokens sit in a classic SPL token account (the *vault*)
  whose token owner is the vault authority PDA. A program-owned *state* PDA keeps the mint, the
  vault key, the ER validator and a 16-slot ledger of who owns how much. Deposits and
  withdrawals move real tokens on the base layer. The state can be delegated to an Ephemeral Rollup, where users move ledger balances
  between slots (`Transfer`) without touching tokens; commit + undelegate brings the ledger back
  and withdrawals resume. The vault token account and its authority are never delegated.

  PDAs (this program):
    state            ["state", mint, validator] holds the ledger; delegated to the ER
    vault authority  ["auth", state]            token owner of the vault; signs withdrawals
  (`MagicSVM.Token.vaultWithdrawSigned` signs with a 4-byte tag, so the authority seed is "auth".)

  State layout (744 bytes):
    [0]        bump        u8 (canonical bump of the state PDA)
    [1]        auth_bump   u8 (canonical bump of the vault authority PDA)
    [2]        decimals    u8 (of the mint)
    [3..8)     padding
    [8..40)    mint        pubkey
    [40..72)   vault       pubkey (the SPL token account validated at Init)
    [72..712)  slots       16 x { owner pubkey (32), balance u64 (8) }; slot i at 72 + 40 * i.
                           A slot whose owner is all zeros is free.
    [712..744) validator   pubkey (the only ER validator the state is ever delegated to)

  Instructions (first byte of data is the opcode; flags: W = writable, S = signer; integers LE):

  | op | name                | accounts                                                         | data                                              | layer |
  |----|---------------------|------------------------------------------------------------------|---------------------------------------------------|-------|
  | 0  | Init                | payer(W,S), state(W), mint, vault, system_program                | [0, validator pubkey]  (33 bytes)                 | base  |
  | 1  | Deposit             | user(S), state(W), user_token(W), vault(W), mint, token_program  | [1, slot u8, amount u64]  (10 bytes)              | base  |
  | 2  | Withdraw            | user(S), state(W), dst_token(W), vault(W), mint, token_program,  | [2, slot u8, amount u64]  (10 bytes)              | base  |
  |    |                     | vault_authority                                                  |                                                   |       |
  | 3  | Transfer            | user(S), state(W)                                                | [3, from_slot u8, to_slot u8, amount u64] (11 B)  | both  |
  | 4  | Delegate            | payer(W,S), state(W), owner_program, buffer(W),                  | [4, commit_frequency_ms u32]  (5 bytes; any       | base  |
  |    |                     | delegation_record(W), delegation_metadata(W), system_program,    |  further bytes are ignored)                       |       |
  |    |                     | delegation_program                                               |                                                   |       |
  | 5  | Commit              | payer(S), magic_program, magic_context(W), state(W)              | [5]                                               | ER    |
  | 6  | CommitAndUndelegate | payer(S), magic_program, magic_context(W), state(W)              | [6]                                               | ER    |
  | —  | Undelegate callback | state(W), buffer(S), payer(W,S), system_program                  | [196, 28, 41, 206, 48, 37, 51, 167] ++            | base  |
  |    |                     |                                                                  |  borsh(Vec<Vec<u8>> seeds); sent by the           |       |
  |    |                     |                                                                  |  delegation program, never by clients             |       |

  Rules:
  - No account may appear twice in ops 0–3 (`InvalidAccountData`).
  - Init: `state` = canonical PDA `["state", mint, validator]` (`InvalidSeeds`), still empty
    (`AccountAlreadyInitialized`). `mint` is an initialized classic SPL Token mint, `vault` an
    initialized, unfrozen classic SPL token account of that mint whose token owner is the vault
    authority PDA, with no delegate and no close authority. Token-2022 mints or accounts fail with
    `IllegalOwner`, a vault owned by anyone else with `IllegalOwner`, everything else with
    `InvalidAccountData`. Tokens already in the vault are not credited to anyone. Lamports
    pre-funded at the state address are fine. `validator` must not be all zeros
    (`InvalidArgument`). It is part of the state's address, so it can never change and nobody
    can take the vault for a mint away from other validators by initializing it first.
  - Deposit / Withdraw / Transfer need `state` owned by this program (`IllegalOwner` otherwise,
    e.g. on the base layer while it is delegated), writable and 744 bytes (`InvalidAccountData`);
    `user` must sign; `amount > 0` and every slot `< 16` (`InvalidArgument`).
  - Deposit: `vault` and `mint` must be the stored keys (`InvalidAccountData`); `token_program`
    must be classic SPL Token (`IncorrectProgramId`). The slot must be free (the user claims it)
    or already the user's (`MissingRequiredSignature` otherwise). Credits the slot, then
    transfers `amount` from `user_token` (owned or delegated to `user`) into the vault with
    `TransferChecked`; the vault balance must grow by exactly `amount`.
  - Withdraw: same key checks; the slot owner must be `user` (`MissingRequiredSignature`) and its
    balance at least `amount` (`InsufficientFunds`). Debits the slot, then transfers from the
    vault to `dst_token` (any token account of the mint) signed by the vault authority; the vault
    balance must drop by exactly `amount`. Slots are never freed.
  - Transfer: `from_slot` owner must be `user` (`MissingRequiredSignature`), `to_slot` must be
    claimed and differ from `from_slot` (`InvalidArgument`), balance at least `amount`
    (`InsufficientFunds`). Works on the base layer and on the ER while delegated.
  - Delegate / Commit / CommitAndUndelegate: any signing payer, as in ephemeral-rollups-sdk.
    Delegate needs `state` owned by this program and writable; `buffer` = `["buffer", state]`
    under this program, `delegation_record` / `delegation_metadata` = the delegation program's
    PDAs for `state`. `commit_frequency_ms = 0xFFFFFFFF` means no periodic commits. Delegate
    always delegates to the stored validator: callers cannot choose one (example policy, not a
    `MagicSVM` rule; `MagicSVM.delegateN` still takes any validator).
  - On the ER only delegated accounts are writable, so Deposit and Withdraw (which write the
    vault) cannot run there; the validator rejects them before execution. The program cannot
    tell the ER from the base layer (the ER's copy of the state is owned by this program), so
    custody relies on that ER rule: a deposit that ran on the ER would credit the ledger
    without moving base-layer tokens.
  - Invariant (model: `MagicExamples.VaultModel`): vault token amount ≥ Σ slot balances after
    every instruction, with equality unless someone sent tokens straight to the vault.

  Trust and limits (this is an example, not a production vault):
  - The validator in the state's seeds decides the committed ledger and is the only one that can
    commit or undelegate (the delegation program accepts commits only from the validator recorded
    at delegation). Depositors pick the vault of a validator they trust: a dishonest validator can
    commit any ledger. If that validator stops, a delegated state stays delegated and withdrawals
    stay blocked.
  - Any payer may delegate (to the stored validator), which pauses deposits and withdrawals
    until someone commits and undelegates on the ER (any payer may do that too).
  - 16 slots, never freed: anyone can claim free slots with 1-unit deposits.
  - A mint with a freeze authority can have the vault frozen, which blocks withdrawals.

  Errors are Solana `ProgramError` codes (`LeanSVM.Err`); `InvalidInstructionData` for an unknown
  opcode or short data, `NotEnoughAccountKeys` for missing accounts. SPL Token and delegation
  program errors pass through.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import MagicSVM.Consts
import MagicSVM.Seeds
import MagicSVM.System
import MagicSVM.Delegate
import MagicSVM.Intent
import MagicSVM.Undelegate
import MagicSVM.Token

open LeanSVM
open LeanSVM.CPI
open MagicSVM

namespace MagicExamples.Vault

abbrev STATE_SIZE : UInt64 := 744
abbrev OFF_BUMP : UInt64 := 0
abbrev OFF_AUTH_BUMP : UInt64 := 1
abbrev OFF_DECIMALS : UInt64 := 2
abbrev OFF_MINT : UInt64 := 8
abbrev OFF_VAULT : UInt64 := 40
abbrev OFF_SLOTS : UInt64 := 72
abbrev OFF_VALIDATOR : UInt64 := 712
abbrev SLOT_SIZE : UInt64 := 40
abbrev NUM_SLOTS : UInt64 := 16

/-- `"stat"` as a little-endian `u32`; the fifth seed byte is `'e'`. -/
abbrev STATE_SEED_W0 : UInt32 := 0x74617473
abbrev STATE_SEED_B4 : UInt8 := 0x65
/-- `"auth"` as a little-endian `u32`: the vault authority seed. -/
abbrev AUTH_TAG : UInt32 := 0x68747561

/-- The state is this program's, writable and full size. Fails while delegated (the delegation
    program owns it on the base layer then). -/
@[noinline] def checkState (state : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr state) progId) Err.illegalOwner
  SolanaM.require (← AccountView.isWritable state) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen state) == STATE_SIZE) Err.invalidAccountData

/-- Pointer to ledger slot `i` (`InvalidArgument` unless `i < 16`). -/
@[inline] def slotPtr (state : AccountView) (i : UInt8) : SolanaM Ptr := do
  SolanaM.require (i.toUInt64 < NUM_SLOTS) Err.invalidArgument
  return AccountView.dataPtr state + (OFF_SLOTS + i.toUInt64 * SLOT_SIZE)

/-- `op = 0`. `validator` points at the 32-byte validator pubkey in the instruction data. -/
@[noinline] def init (a0 : AccountView) (progId validator : Ptr) : SolanaM Unit := do
  let payer   := a0
  let state   ← AccountView.nextCursor payer
  let mint    ← AccountView.nextCursor state
  let vault   ← AccountView.nextCursor mint
  let sysProg ← AccountView.nextCursor vault
  AccountView.requireNonDup payer
  AccountView.requireNonDup state
  AccountView.requireNonDup mint
  AccountView.requireNonDup vault
  AccountView.requireNonDup sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable state) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require ((← AccountView.dataLen state) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← keyEq4 validator 0 0 0 0)) Err.invalidArgument

  -- 96 state seed group ["state", mint, validator], 8 "state", 8 "auth", 8 bumps (state @0,
  -- auth @1), 32 PDA out, 32 auth seed group (2 x 16)
  let buf ← stackAlloc 184
  let stateTag  := buf + 96
  let authTag   := buf + 104
  let bump      := buf + 112
  let out       := buf + 120
  let authSeeds := buf + 152
  storeU32 stateTag 0 STATE_SEED_W0
  storeU8 stateTag 4 STATE_SEED_B4
  storeU32 authTag 0 AUTH_TAG
  let seeds ← Seeds.write3 buf stateTag 5 (AccountView.keyPtr mint) 32 validator 32
  SolanaM.require ((← tryFindProgramAddress seeds 3 progId out bump) == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq out (AccountView.keyPtr state)) Err.invalidSeeds
  -- `out` becomes the vault authority `["auth", state]` (its bump at `bump + 1`).
  let auth ← Seeds.write2 authSeeds authTag 4 (AccountView.keyPtr state) 32
  SolanaM.require ((← tryFindProgramAddress auth 2 progId out (bump + 1)) == 0) Err.invalidSeeds
  let decimals ← Token.requireMint mint
  Token.requireTokenAccount vault (AccountView.keyPtr mint) out

  createPdaWithSigners sysProg payer state STATE_SIZE progId (← Seeds.addBump buf bump 3)
  AccountView.writeDataU8 state OFF_BUMP (← loadU8 bump 0)
  AccountView.writeDataU8 state OFF_AUTH_BUMP (← loadU8 bump 1)
  AccountView.writeDataU8 state OFF_DECIMALS decimals
  pubkeyCopy (AccountView.dataPtr state + OFF_MINT) (AccountView.keyPtr mint)
  pubkeyCopy (AccountView.dataPtr state + OFF_VAULT) (AccountView.keyPtr vault)
  pubkeyCopy (AccountView.dataPtr state + OFF_VALIDATOR) validator

/-- `op = 1` (`withdraw = false`) and `op = 2` (`withdraw = true`): accounts
    `[user, state, token, vault, mint, token_program, (vault_authority)]`, data `[op, slot, amount]`. -/
@[noinline] def moveTokens (a0 : AccountView) (progId ixPtr : Ptr) (withdraw : Bool) : SolanaM Unit := do
  let user      := a0
  let state     ← AccountView.nextCursor user
  let token     ← AccountView.nextCursor state
  let vault     ← AccountView.nextCursor token
  let mint      ← AccountView.nextCursor vault
  let tokenProg ← AccountView.nextCursor mint
  AccountView.requireNonDup user
  AccountView.requireNonDup state
  AccountView.requireNonDup token
  AccountView.requireNonDup vault
  AccountView.requireNonDup mint
  AccountView.requireNonDup tokenProg
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkState state progId
  let amount ← loadU64 ixPtr 2
  SolanaM.require (amount > 0) Err.invalidArgument
  let slot ← slotPtr state (← loadU8 ixPtr 1)
  let d := AccountView.dataPtr state
  SolanaM.require (← pubkeyEq (d + OFF_VAULT) (AccountView.keyPtr vault)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + OFF_MINT) (AccountView.keyPtr mint)) Err.invalidAccountData
  let decimals ← AccountView.readDataU8 state OFF_DECIMALS
  let balance ← loadU64 slot 32
  if withdraw then
    let vaultAuth ← AccountView.nextCursor tokenProg
    AccountView.requireNonDup vaultAuth
    SolanaM.require (← pubkeyEq slot (AccountView.keyPtr user)) Err.missingRequiredSignature
    storeU64 slot 32 (← checkedSub64 balance amount Err.insufficientFunds)
    Token.vaultWithdrawSigned tokenProg vault mint token vaultAuth amount decimals AUTH_TAG
      (AccountView.keyPtr state) (← AccountView.readDataU8 state OFF_AUTH_BUMP)
  else
    if (← keyEq4 slot 0 0 0 0) then
      pubkeyCopy slot (AccountView.keyPtr user)
    else
      SolanaM.require (← pubkeyEq slot (AccountView.keyPtr user)) Err.missingRequiredSignature
    storeU64 slot 32 (← checkedAdd64 balance amount)
    Token.vaultDeposit tokenProg token mint vault user amount decimals

/-- `op = 3`: move `amount` of ledger balance from the user's slot to another claimed slot. -/
@[noinline] def transfer (a0 : AccountView) (progId ixPtr : Ptr) : SolanaM Unit := do
  let user  := a0
  let state ← AccountView.nextCursor user
  AccountView.requireNonDup user
  AccountView.requireNonDup state
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkState state progId
  let fromIdx ← loadU8 ixPtr 1
  let toIdx ← loadU8 ixPtr 2
  let amount ← loadU64 ixPtr 3
  SolanaM.require (amount > 0 && fromIdx != toIdx) Err.invalidArgument
  let src ← slotPtr state fromIdx
  let dst ← slotPtr state toIdx
  SolanaM.require (← pubkeyEq src (AccountView.keyPtr user)) Err.missingRequiredSignature
  SolanaM.require (!(← keyEq4 dst 0 0 0 0)) Err.invalidArgument
  storeU64 src 32 (← checkedSub64 (← loadU64 src 32) amount Err.insufficientFunds)
  storeU64 dst 32 (← checkedAdd64 (← loadU64 dst 32) amount)

/-- `op = 4`: delegate the state to its validator. -/
@[noinline] def delegate (a0 : AccountView) (progId ixPtr : Ptr) : SolanaM Unit := do
  let a ← DelegateAccounts.parse a0
  checkState a.pda progId
  let cfm ← loadU32 ixPtr 1
  -- Delegation zeroes the state's data: copy the seeds ["state", mint, validator] to the stack
  -- first.
  let buf ← stackAlloc 72
  storeU32 buf 0 STATE_SEED_W0
  storeU8 buf 4 STATE_SEED_B4
  pubkeyCopy (buf + 8) (AccountView.dataPtr a.pda + OFF_MINT)
  pubkeyCopy (buf + 40) (AccountView.dataPtr a.pda + OFF_VALIDATOR)
  let bump ← AccountView.readDataU8 a.pda OFF_BUMP
  delegate3 a progId buf 5 (buf + 8) 32 (buf + 40) 32 bump STATE_SIZE cfm (buf + 40)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  if (← tryHandleUndelegate n a0 ix progId STATE_SIZE) then return ()
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len >= 33) Err.invalidInstructionData
    init a0 progId (ix.ptr + 1)
  else if op == 1 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    SolanaM.require (ix.len >= 10) Err.invalidInstructionData
    moveTokens a0 progId ix.ptr false
  else if op == 2 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    SolanaM.require (ix.len >= 10) Err.invalidInstructionData
    moveTokens a0 progId ix.ptr true
  else if op == 3 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    SolanaM.require (ix.len >= 11) Err.invalidInstructionData
    transfer a0 progId ix.ptr
  else if op == 4 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    SolanaM.require (ix.len >= 5) Err.invalidInstructionData
    delegate a0 progId ix.ptr
  else if op == 5 || op == 6 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let magicProg ← AccountView.nextCursor a0
    let magicCtx  ← AccountView.nextCursor magicProg
    let state     ← AccountView.nextCursor magicCtx
    if op == 6 then commitAndUndelegate1 a0 state magicProg magicCtx
    else commit1 a0 state magicProg magicCtx
  else
    SolanaM.fail Err.invalidInstructionData

end MagicExamples.Vault
