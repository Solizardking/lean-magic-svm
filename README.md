# lean-magic-svm

Write MagicBlock Ephemeral Rollup (ER) programs in Lean 4. `MagicSVM` gives a
[lean-svm](https://github.com/aeyakovenko/lean-svm) program (Lean 4 compiled to certified sBPF v3)
the ER calls: delegate an account, commit it from the ER, commit and undelegate it, and handle
the delegation program's undelegate callback. It also has SPL Token helpers for program-owned
vaults. Wire formats match `ephemeral-rollups-sdk` (pinocchio) byte for byte.

| Path | What |
| --- | --- |
| `MagicSVM/` | The library (API below). `Wire.lean`: golden wire checks. `Proofs/Guard.lean`: guard theorems. |
| `MagicExamples/Counter.lean` | Minimal ER counter (1–4 seeds; undelegates 1–3). |
| `MagicExamples/Vault.lean` | ER-aware SPL token vault: deposit / withdraw on the base layer, ledger transfers on the ER. `VaultModel.lean` proves its accounting on a `Nat` model. |
| `harness/` | `magic-svm-test` crate: LiteSVM with the real delegation program and a mock Magic program. |
| `ts/` | `@magicblock-labs/lean-magic-svm`: generic TS encoders, PDA helpers, an `@solana/kit` adapter ([contract](ts/README.md)). |
| `vectors/` | Golden encodings generated from the Rust API crates; checked by Lean, Rust and TS. |
| `scripts/` | `verify-all.sh`, `check-axioms.sh`, `bump-upstream.sh`, `devnet-lifecycle.sh`. |

Upstream lean-svm is pinned to `6de33b9de8e6f5071ac909636419ddb906119442`
(`leanprover/lean4:v4.36.0`). Both examples compile CERTIFIED (compat mode, see
[Trusted base](#trusted-base-and-what-is-proved)).

## Quick start

**1. Require it** in your `lakefile.toml`, pinned to a commit. Your `lean-toolchain` must match
this repo's.

```toml
[[require]]
name = "lean-magic-svm"
git = "<this repository's URL>"
rev = "<full commit sha>"
```

**2. Write the entrypoint.** Call `tryHandleUndelegate` first, then dispatch your own opcodes.
Import the narrow modules, never `LeanSVM` or `MagicSVM` as a whole (the compiler and the
proofs are large). This compiles CERTIFIED (about 17 KB):

```lean
import LeanSVM.Runtime
import LeanSVM.Input
import MagicSVM.Delegate
import MagicSVM.Intent
import MagicSVM.Undelegate

open LeanSVM MagicSVM

namespace MyProgram

/-- Data length of the delegated PDA `["state"]` (byte 0: its bump). At most 10240. -/
abbrev STATE_SIZE : UInt64 := 16

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  -- The delegation program calls back here to recreate the account after undelegation.
  if (← tryHandleUndelegate n a0 ix progId STATE_SIZE) then return ()
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 1 then
    -- Delegate (base layer). Accounts: see `DelegateAccounts`.
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    let a ← DelegateAccounts.parse a0
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr a.pda) progId) Err.illegalOwner
    -- Delegation zeroes the account's data: seeds and bump must not point into it.
    let seed ← stackAlloc 8
    storeU32 seed 0 0x74617473 -- "stat"
    storeU8 seed 4 0x65        -- "e"
    let bump ← AccountView.readDataU8 a.pda 0
    delegate1 a progId seed 5 bump STATE_SIZE
  else if op == 2 || op == 3 then
    -- Commit / commit + undelegate (ER). Accounts: payer(S), magic program, magic context(W), state(W).
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let magicProg ← AccountView.nextCursor a0
    let magicCtx  ← AccountView.nextCursor magicProg
    let state     ← AccountView.nextCursor magicCtx
    if op == 3 then commitAndUndelegate1 a0 state magicProg magicCtx
    else commit1 a0 state magicProg magicCtx
  else
    SolanaM.fail Err.invalidInstructionData

end MyProgram
```

Your own opcodes must not start with the 8-byte callback discriminator
`[196, 28, 41, 206, 48, 37, 51, 167]`.

**3. Build** with the certified compiler:

```sh
lake build MyProgram
lake exe magic-build MyProgram MyProgram.entrypoint build/my_program.so --require-certified
```

`magic-build <Module> <Decl> <out.so> [--fast | --require-certified]` tries certified compilation
first. Without a flag it falls back to the fast, uncertified compiler and prints
`UNCERTIFIED: <reason>` (exit 0). `--require-certified` makes that fatal.

**4. Test** with the harness as a git dev-dependency (`magic-svm-test = { git = "<this
repository's URL>", rev = "<sha>" }`). Sketch:

```rust
use magic_svm_test::*;
use solana_signer::Signer;

let so = std::fs::read("build/my_program.so").unwrap();
let mut base = base_layer_with(&MY_ID, &so);     // real delegation program (devnet dump)
let validator = Validator::new(&mut base);
let payer = funded(&mut base);
ok(send(&mut base, &payer, &[my_delegate_ix], &[]));
let mut er = er_layer_with(&MY_ID, &so);         // mock Magic program
clone_account(&base, &mut er, &state, &MY_ID);
ok(send_er(&mut er, &payer, &[my_er_ix], &[state]));  // rejects writes to non-delegated accounts
ok(send(&mut er, &payer, &[my_commit_and_undelegate_ix], &[]));
assert_eq!(take_intents()[0].data, oracle::intent_data(1, true));
let acc = er.get_account(&state).unwrap();
ok(validator.settle(&mut base, &state, &MY_ID, acc.data, acc.lamports, 1, true, &payer.pubkey()));
// `settle` runs the real CommitState + Finalize + Undelegate, which calls your callback.
```

## API (`MagicSVM`)

All functions run in `SolanaM` and fail with Solana `ProgramError` codes (`LeanSVM.Err`).
`AccountView`s are input-buffer pointers; `progId` is the program id pointer from
`Input.parseIxOnly`.

| Function | Layer | What it does |
| --- | --- | --- |
| `DelegateAccounts.parse a0` | base | Reads 8 accounts: payer(W,S), pda(W), owner program, buffer(W) = `["buffer", pda]` under your program, delegation record(W), delegation metadata(W), System, delegation program. |
| `delegate1`…`delegate4 a progId (p0 l0 …) bump dataLen (commitFrequencyMs := u32::MAX) (validatorPtr := 0)` | base | Delegates a PDA with 1–4 seeds (each ≤ 32 bytes; `pN` pointer, `lN` length) and its bump. `dataLen` must equal the account's length (≤ 10240). `validatorPtr = 0` means any validator. Copies data to the buffer, hands the PDA to the delegation program, CPIs `Delegate`, closes the buffer to the payer. **A 4-seed PDA cannot be undelegated in v0.1.** |
| `commit1`…`commit3 payer a0 … magicProg magicCtx` | ER | `ScheduleIntentBundle` commit of 1–3 accounts. |
| `commitAndUndelegate1`…`3` | ER | Same, then undelegate. |
| `tryHandleUndelegate n a0 ix progId maxDataLen` | base | If `ix` is the undelegate callback, handles it and returns `true`; otherwise `false`, touching nothing. Call it first. `maxDataLen`: the largest account you delegate. |
| `processUndelegation delegated buffer payer sysProg progId cbPtr cbLen maxDataLen` | base | The callback itself (1–3 seeds): checks the buffer, re-derives the PDA, `CreateAccount` rent-exempt, copies the committed data. |
| `rentMinimumBalance space` | any | `Rent::minimum_balance(space)` from the Rent sysvar, exact integer math. |
| `createPdaWithSigners sysProg payer pda space owner signers` | base | Creates a PDA even if someone pre-funded its address. `Seeds.withBumpN` builds `signers`. |
| `closePdaToPayer payer pda` | any | Zeroes, drains and hands a program-owned account back to System. |
| `Seeds.writeN` / `Seeds.withBumpN` / `Seeds.addBump` | any | Static seed descriptors for `tryFindProgramAddress` and signed CPIs. |
| `checkDelegationProg` / `checkMagicProg` / `checkMagicContext`, `keyEq4` | any | Canonical-id checks. |

`MagicSVM.Token` (classic SPL Token only; Token-2022 programs and accounts are rejected):

| Function | What it does |
| --- | --- |
| `requireMint mint` | Initialized SPL mint; returns its decimals. |
| `requireTokenAccount acc mint owner` | Initialized, unfrozen SPL token account of `mint` owned by `owner`, no delegate, no close authority. Use it once, when you store a vault's key. |
| `tokenAmount acc` | Balance of an account `requireTokenAccount` accepted. |
| `vaultDeposit tokenProg src mint vault user amount decimals` | `TransferChecked` signed by `user`; requires the vault to grow by exactly `amount`. |
| `vaultWithdrawSigned tokenProg vault mint dst auth amount decimals tag key bump` | `TransferChecked` signed by the PDA `[tag (4 bytes), key (32 bytes), bump]`; requires the vault to drop by exactly `amount`. |

Neither transfer helper checks the vault or the mint: compare them with your stored keys on
every call.

## Access rules

The same as `ephemeral-rollups-sdk` (pinocchio). MagicSVM adds no app policy:

- Delegate: the payer signs. The buffer is `["buffer", pda]` under the owner program; the PDA is
  reassigned to the delegation program signed by its own seeds; the buffer is closed to the payer.
- Commit and commit + undelegate: the payer signs. The Magic program, not the SDK, enforces
  delegation and ownership of the committed accounts.
- Undelegate callback: the buffer signs, is owned by the delegation program and is
  `["undelegate-buffer", delegated]`; the bump comes from the callback seeds.
- Lean-only checks, not extra policy: Lean CPIs go to whichever program account is passed, so
  MagicSVM checks the delegation, Magic, Magic-context and System program ids where Rust
  hard-codes them. It also rejects duplicate account entries and the same `AccountView` passed
  twice to `commitN` / `commitAndUndelegateN`, including as the payer or Magic context (Rust
  deduplicates).
- Known divergence: the callback takes 1–3 seeds (Rust: up to 16).
- No authority gating: any signer may delegate, commit or commit + undelegate. Programs add their
  own gates if they need them.

## Examples, sizes and compute units

Both examples are documented in their file headers (layout, instruction table, errors). The
vault keeps one state per (mint, ER validator), `["state", mint, validator]`, so nobody can claim
a mint's vault by initializing it first.

| Program | ELF | Certified |
| --- | ---: | --- |
| `build/counter.so` | 37,112 B | yes (compat) |
| `build/vault.so` | 29,592 B | yes (compat) |

Compute units per instruction, from `cargo test --manifest-path harness/Cargo.toml --test
cu_report -- --nocapture`. Whole top-level instruction, CPIs included. ER rows use the mock
Magic program (150 CU), so real ER commits cost more. The callback row is the program's own
share of the delegation program's `Undelegate`. Vault Init, Delegate and the callback derive PDAs
from random test keys, so they vary by about 1,500 CU per extra bump attempt between runs.

| Program | Instruction | Layer | CU |
| --- | --- | --- | ---: |
| Counter | Init (2 seeds) | base | 7,205 |
| Counter | Increment | base / ER | 93 |
| Counter | Delegate (2 seeds) | base | 38,156 |
| Counter | Commit (1 account) | ER | 1,554 |
| Counter | CommitAndUndelegate (1 account) | ER | 1,553 |
| Counter | Undelegate callback (2 seeds) | base | 17,032 |
| Vault | Init | base | 11,975 |
| Vault | Deposit | base | 1,700–1,705 |
| Vault | Withdraw | base | 1,755 |
| Vault | Transfer | base / ER | 207 |
| Vault | Delegate (3 seeds) | base | 25,241 |
| Vault | Commit | ER | 1,542 |
| Vault | CommitAndUndelegate | ER | 1,542 |
| Vault | Undelegate callback (3 seeds) | base | 6,550 |

## Verify

```sh
scripts/verify-all.sh        # clean clone of HEAD: lake build, certified counter + vault,
                             # cargo test, pnpm install/typecheck/test, no sorry, axioms
scripts/check-axioms.sh      # every theorem uses only propext, Classical.choice, Quot.sound
scripts/bump-upstream.sh <sha>  # re-pin lean-svm, lake update, verify-all on the uncommitted bump
```

`verify-all.sh` prints a step table and the sha256 of both programs, and exits non-zero if any
step fails (`--include-uncommitted` verifies the working tree's tracked changes;
`VERIFY_DEPS_FROM=<repo>` reuses that repo's `.lake/packages`). CI runs it on every push and pull
request. A clean run takes about 5 minutes on 16 cores.

`scripts/devnet-lifecycle.sh` (needs `DEVNET_CONFIRM=yes`) deploys the vault under a new
program id, checks the deployed bytes against the local build, and runs init, deposit,
delegate, an ER transfer, commit, commit + undelegate and withdraw, printing signatures and CUs.
It costs about 0.22 SOL of devnet SOL, ~0.2 of it reclaimable with `solana program close`.

Devnet run (2026-12-16): vault program `5KzV46hLFJfyhACkM1memKrJsGRdhtFas2fUrNRAruW9`, deployed
bytes equal `build/vault.so` (sha256 `daf01857…2cb94`), ER `devnet-as.magicblock.app`
(validator `MAS1Dt9q…`).

| Step | Layer | CU | Signature |
|---|---|---:|---|
| Init | base | 8,975 | `5pQEAqxB…Vessi8V` |
| Deposit 1000 | base | 1,700 | `4dHLpfEE…z9v1o5jk` |
| Deposit 1 | base | 1,700 | `3ApxhUFi…cvgs1W3iTTohi` |
| Delegate | base | 32,741 | `2XWwzVdb…wnzzgC1oCYj` |
| Transfer 250 | ER | 207 | `2N6dG2A5…DkA8mjWb4SD` |
| Commit | ER | 22,567 | `3UiJxzY3…mppj7QrwGk` |
| Commit + undelegate | ER | 22,567 | `QwiFwZGh…n86cw8GFue8S` |
| Withdraw 750 | base | 1,755 | `2QuXLc4Y…5vBXmUcqDSW` |
| Withdraw 251 | base | 1,755 | `ipBxdCsP…KgNomSESAqBxdV` |

The vault ended empty. Full signatures are in `build/devnet/lifecycle.log` after a run.

To regenerate the golden vectors: `UPDATE_VECTORS=1 cargo test --manifest-path
harness/Cargo.toml --test vectors`.

## Trusted base and what is proved

Proved (kernel-checked, axioms limited to `propext`, `Classical.choice`, `Quot.sound`):

- Guard theorems (`MagicSVM/Proofs/Guard.lean`): the callback rejects an unsigned buffer and a
  duplicate stub before touching memory; commit rejects an unsigned payer, a count outside 1–3
  and aliased account views; delegate rejects an unsigned payer. They are about lean-svm's
  `SolanaM` model of the functions.
- Vault accounting (`MagicExamples/VaultModel.lean`): deposit, withdraw and transfer conserve the
  ledger, withdraw never exceeds a balance, and `vault ≥ Σ balances` is preserved. This is a pure
  `Nat` model, **not** the compiled program.

Checked, not proved: wire encodings against vectors generated from the Rust API crates (`#guard`
at build time, plus Rust and TS tests); the compiled programs against the real SPL Token and
delegation programs in LiteSVM (lifecycle, randomized and adversarial suites, including blind
ones).

Trusted:

- The lean-svm compiler. `magic-build` uses its default **compat** certification: certified
  lowering, validated optimizer passes, and refinement of the shipped ELF. It does not run
  **strict** mode's source-bound replay of the lowering, which both examples fail at the pinned
  lean-svm ("replay inline returns disagree on resume location"), so the step from Lean source to
  the compiler's IR is trusted.
- lean-svm's `SolanaM` semantics and runtime library; the Solana runtime; SPL Token; the
  delegation program (`harness/fixtures/dlp.so`, a devnet dump); the Magic program (mocked in
  tests); and the ER validator, which decides what state gets committed.

Model-to-code gap: no theorem connects `VaultModel` to `Vault.lean`, or the guard theorems to the
ELF beyond compat certification. The harness suites are the evidence that the compiled vault
keeps `vault.amount == Σ ledger + donations`.

## ER caveats

- **Stale program bytes.** After a base-layer upgrade, the ER may run the old program for about
  60 s. Wait before sending ER transactions that need the new code.
- **Large transactions.** The ER accepts transactions over 1232 bytes. Send them with
  `sendErTransaction` (`ts/src/kit.ts`); web3.js `serialize()` and kit's sendable checks reject
  them.
- **Only delegated accounts are writable on the ER.** The engine (`access_is_valid`) rejects any
  transaction that writes a non-delegated account other than the fee payer; signing does not
  exempt it. The vault depends on this: its program cannot tell the ER from the base layer, so a
  deposit that ran on the ER would credit the ledger without moving tokens. If a vault token
  account were ever delegated (eSPL), that protection would be gone.
- **Commits cost.** Any signer can commit. The delegation program charges 0.001 SOL per finalized
  commit after the first, at undelegation, out of the delegation PDAs' balance; from an account's
  25th commit the ER also charges the fee payer per account. Spam commits drain that budget.
- **Delegation rent.** On undelegation the record and metadata rent is split between the
  delegator (refund), the protocol fees vault and the validator fees vault (for example 125,040 +
  300,000 + 2,700,000 lamports): about 0.003 SOL per delegation session is not returned. The real
  delegation program sends the refund only to the original delegator.
- **Validator liveness.** Only the validator recorded at delegation can commit or undelegate. If
  it stops, the account stays delegated: for the vault, withdrawals stay blocked.

## Security review (phase 04)

`solana-audit` over `MagicSVM/` and `MagicExamples/Vault.lean`, plus a blind cross-model review
(`codex-diff`, three chunks, raw diff and the phase invariants only).

Fixed:

| Severity | Finding | Fix |
| --- | --- | --- |
| High | Vault state was `["state", mint]`: whoever ran Init first chose the trusted validator for every depositor of that mint, and a dishonest one could commit a ledger that also rewrote the stored validator. | State is `["state", mint, validator]`; each validator has its own vault per mint and the validator can never change. Tests: other-validator state rejected at Init; two vaults for one mint. |
| Medium | Harness `send_er` let any signer write a non-delegated account; the real engine exempts only the fee payer. | `send_er` matches the engine; new test with signer-marked token accounts on the ER. |
| Low | `commitN` / `commitAndUndelegateN` accepted the same `AccountView` twice, also as the payer or Magic context (wrong intent indices). | Rejected with `InvalidArgument`; four theorems for the committed-account pairs. |
| Low | `vaultDeposit` / `vaultWithdrawSigned` read the vault balance without checking the account; a caller that skipped the stored-key check read garbage. | Both require an SPL Token-owned, 165-byte vault first. |
| Low | Golden delegate check read a malformed validator as `None`. | Fails the check; `#guard` regression. |
| Info | `CERTIFIED` did not say which certification mode. | `magic-build` prints `CERTIFIED (compat)`; trusted base documents it. |

Accepted (documented):

| Severity | Finding | Why |
| --- | --- | --- |
| Medium | Any signer may delegate the vault state, pausing deposits and withdrawals until someone commits and undelegates on the ER; a griefer can repeat it. | SDK access rules (no authority gating). Each round costs the griefer ~0.003 SOL of delegation fees. |
| Medium | A dead or dishonest validator can freeze a delegated vault or commit any ledger, including a truncated one that blocks withdrawals. | The ER validator is trusted for committed state; pick a vault whose validator you trust. |
| Low | `delegate4` delegates a PDA the v0.1 callback cannot undelegate. | Known 1–3 seed limit; documented on `delegate4` and in the counter. |
| Low | 16 vault slots, never freed: anyone can claim free slots with 1-unit deposits. A mint freeze authority can freeze the vault. | Example limits, in the vault header. |
| Info | The callback is recognised by its 8-byte discriminator. | Programs must not use it as an opcode prefix (Quick start). |

False positives and test-only notes are in the plan log.

## Deferred (v0.2+)

Undelegating 4+ seeds; delegate to any validator (discriminator 19); base and post-commit
actions; ephemeral and Magic accounts; Magic ATA and eSPL custody; Token-2022; ACL / private ERs;
VRF; crank verification; live deposits during an ER session.
