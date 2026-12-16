# MagicSVM TS client contract

`@magicblock-labs/lean-magic-svm` (private) holds the generic client pieces for programs built
with `MagicSVM`: wire encoders for the delegation and Magic programs, PDA seed helpers, and an
`@solana/kit` adapter. It has no program-specific builders. Each program documents its own
instruction table (see `MagicExamples/Counter.lean` and `MagicExamples/Vault.lean`) and builds
its instructions from these pieces.

All integers are little-endian. `u64` inputs take `bigint` (or a safe `number`). Public keys are
base58 strings or 32-byte `Uint8Array`s (`AddressInput`).

## Vectors

`pnpm -C ts test` checks the encoders against the golden vectors in `vectors/`, which the Rust
harness generates from the Rust API crates (`UPDATE_VECTORS=1 cargo test --test vectors`) and
`MagicSVM/Wire.lean` checks at `lake build`:

| file | entries |
| --- | --- |
| `vectors/delegate.json` | `{commit_frequency_ms, seeds: hex[], validator: hex \| null, data: hex}`: delegation program `Delegate` data |
| `vectors/intent_bundle.json` | `{accounts: 1-3, undelegate, data: hex}`: Magic program `ScheduleIntentBundle` data |
| `vectors/undelegate_callback.json` | `{seeds: hex[], data: hex}`: the callback data the delegation program sends |

## Program ids and PDAs

- `SYSTEM_PROGRAM` = `11111111111111111111111111111111`
- `DELEGATION_PROGRAM` = `DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh`
- `MAGIC_PROGRAM` = `Magic11111111111111111111111111111111111111`
- `MAGIC_CONTEXT` = `MagicContext1111111111111111111111111111111`
- Delegate buffer: `["buffer", pda]` under the owner program (`bufferSeeds`).
- Delegation record: `["delegation", pda]` under `DELEGATION_PROGRAM` (`delegationRecordSeeds`).
- Delegation metadata: `["delegation-metadata", pda]` under `DELEGATION_PROGRAM`
  (`delegationMetadataSeeds`).
- Undelegate buffer: `["undelegate-buffer", pda]` under `DELEGATION_PROGRAM`
  (`undelegateBufferSeeds`); it signs the undelegate callback.

## Root entry (no runtime dependencies)

- `delegateInstructionData({commitFrequencyMs, seeds, validator?})`: `0u64` discriminator +
  Borsh `DelegateArgs { commit_frequency_ms: u32, seeds: Vec<Vec<u8>>, validator: Option<Pubkey> }`.
  `NO_PERIODIC_COMMITS` (`u32::MAX`) disables periodic commits. Seeds over 32 bytes throw.
- `scheduleIntentBundleData(accounts: 1 | 2 | 3, undelegate)`: bincode `ScheduleIntentBundle`
  committing the accounts at instruction indices `2 … accounts + 1` (after payer and Magic
  context), optionally undelegating them; no actions.
- `undelegateCallbackData(seeds)`: `UNDELEGATE_CALLBACK_DISCRIMINATOR` + Borsh `Vec<Vec<u8>>`.
- Seed helpers above, byte helpers (`u8`, `u32`, `u64`, `concatBytes`, `borshSeeds`, `hexToBytes`,
  `bytesToHex`, `base58Encode`, `base58Decode`, `addressBytes`, `addressString`).
- Types: `AccountMeta {address, isSigner, isWritable}` and `MagicInstruction {programAddress,
  accounts, data}`, a framework-neutral instruction.

These encode the data the *program* sends in its CPIs; clients normally only need them to check
or simulate. A program's own instructions (opcode + arguments) are defined by that program.

## `./kit` (`@solana/kit` ^8 peer)

- `toKitInstruction(ix)`: `MagicInstruction` → kit `Instruction` (roles from the flags).
- `findBufferPda(programId, pda)`, `findDelegationRecordPda(pda)`, `findDelegationMetadataPda(pda)`,
  `findUndelegateBufferPda(pda)`.
- `getDelegateAccounts({programId, payer, delegated})`: the eight accounts
  `MagicSVM.DelegateAccounts.parse` reads, in order: payer (S, W), delegated PDA (W), owner
  program, buffer (W), delegation record (W), delegation metadata (W), System program,
  delegation program. Programs using `DelegateAccounts.parse` take exactly this list.
- `sendErTransaction(rpc, tx)`: sends a signed transaction as base64 without kit's 1232-byte
  `SendableTransaction` check.

## ER notes for clients

- On the ER only delegated accounts are writable. Instructions that write a non-delegated
  account (for example an SPL token transfer into a base-layer vault) are rejected by the ER
  validator before they run; send those on the base layer after undelegation.
- The ER accepts transactions larger than 1232 bytes. Send them with `sendErTransaction` (or any
  sender that skips the size check), not with web3.js `serialize()`.
- Delegation, commit and commit + undelegate accept any signing payer, as in
  ephemeral-rollups-sdk. On undelegation the delegation program, not the owner program, decides
  where the delegation record / metadata rent goes: against the devnet `dlp.so` fixture most of
  it goes to the protocol and validator fee vaults and the payer gets back the remainder.
