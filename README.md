# lean-magic-svm

MagicBlock Ephemeral Rollups SDK for lean-svm (Lean 4 -> Solana sBPF), on upstream
[aeyakovenko/lean-svm](https://github.com/aeyakovenko/lean-svm) (pinned in `lakefile.toml`).

- `MagicSVM/`: delegate (1-4 seeds, commit frequency, optional validator), commit /
  commit-and-undelegate intents (1-3 accounts), the delegation program's undelegate callback
  (1-3 seeds), golden wire specs (`Wire.lean`) and guard proofs (`Proofs/Guard.lean`).
- `MagicSVM/Token.lean`: base-layer SPL Token custody helpers for program-owned vaults
  (`requireMint`, `requireTokenAccount`, `tokenAmount`, `vaultDeposit`, `vaultWithdrawSigned`).
  Classic SPL Token only; Token-2022 programs and accounts are rejected.
- `MagicExamples/Counter.lean`: a minimal ER counter. Its header documents the account layout
  and the instruction table. (Upstream lean-svm already owns the `Examples` namespace.)
- `MagicExamples/Vault.lean`: a minimal ER-aware SPL token vault (deposit / withdraw on the base
  layer, ledger transfers on the ER). Its header documents the layout and instruction table.
  `MagicExamples/VaultModel.lean` proves deposit / withdraw / transfer conservation and the
  balance bound for a pure `Nat` model of its accounting; the theorems are about that model, not
  the compiled program, which the harness tests against the real SPL Token program.
- `harness/`: the `magic-svm-test` crate (LiteSVM 0.18.2). It runs the real devnet delegation
  program (`harness/fixtures/`) and a mock Magic program that records `ScheduleIntentBundle` CPIs.
- `vectors/`: golden encodings generated from the Rust API crates and checked from Lean.
- `ts/`: `@magicblock-labs/lean-magic-svm`, generic TS encoders, PDA helpers and an
  `@solana/kit` adapter (contract in `ts/README.md`).

## Build and test

```sh
lake build MagicSVM MagicExamples
lake exe magic-build MagicExamples.Counter MagicExamples.Counter.entrypoint build/counter.so
lake exe magic-build MagicExamples.Vault MagicExamples.Vault.entrypoint build/vault.so
cargo test --manifest-path harness/Cargo.toml
pnpm -C ts install && pnpm -C ts typecheck && pnpm -C ts test
```

Both examples compile CERTIFIED (counter 36592 B, vault 28920 B at the pinned lean-svm).

`magic-build <Module> <Decl> <out.so> [--fast | --require-certified]` tries the certified
compiler first. If certification fails, it falls back to the fast compiler, prints
`UNCERTIFIED: <reason>` and exits 0. Pass `--require-certified` to make that failure fatal.

To regenerate the vectors, run `UPDATE_VECTORS=1 cargo test --manifest-path harness/Cargo.toml --test vectors`.

Access rules follow `ephemeral-rollups-sdk` (pinocchio):
- Every instruction requires a signing payer.
- The delegation, Magic, Magic-context and System program accounts must have their canonical ids.
- The callback accepts only a signed buffer that the delegation program owns, at
  `["undelegate-buffer", delegated]`.
- No accounts may be duplicated.
- There is no authority gating.
