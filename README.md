# lean-magic-svm

MagicBlock Ephemeral Rollups SDK for lean-svm (Lean 4 -> Solana sBPF), on upstream
[aeyakovenko/lean-svm](https://github.com/aeyakovenko/lean-svm) (pinned in `lakefile.toml`).

- `MagicSVM/`: delegate (1-4 seeds, commit frequency, optional validator), commit /
  commit-and-undelegate intents (1-3 accounts), the delegation program's undelegate callback
  (1-3 seeds), golden wire specs (`Wire.lean`) and guard proofs (`Proofs/Guard.lean`).
- `MagicExamples/Counter.lean`: a minimal ER counter. Its header documents the account layout
  and the instruction table. (Upstream lean-svm already owns the `Examples` namespace.)
- `harness/`: the `magic-svm-test` crate (LiteSVM 0.18.2). It runs the real devnet delegation
  program (`harness/fixtures/`) and a mock Magic program that records `ScheduleIntentBundle` CPIs.
- `vectors/`: golden encodings generated from the Rust API crates and checked from Lean.

## Build and test

```sh
lake build MagicSVM MagicExamples
lake exe magic-build MagicExamples.Counter MagicExamples.Counter.entrypoint build/counter.so
cargo test --manifest-path harness/Cargo.toml
```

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
