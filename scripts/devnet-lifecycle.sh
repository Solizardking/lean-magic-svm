#!/usr/bin/env bash
# Devnet lifecycle of MagicExamples.Vault under a NEW program id. Spends devnet SOL, so it only
# runs with DEVNET_CONFIRM=yes; neither CI nor verify-all runs it.
#
#  1. build build/vault.so (certified) and take its sha256
#  2. create build/devnet/vault-program-keypair.json (new program id) and deploy it
#  3. dump the deployed program; its bytes must equal the local build (trailing zeros allowed)
#  4. create a 0-decimal test mint, the payer's ATA with 1001 tokens, and the vault token account
#     owned by the vault authority PDA ["auth", ["state", mint, validator]]
#  5. run ts/scripts/devnet-lifecycle.ts: Init, Deposit x2, Delegate, ER Transfer, Commit,
#     CommitAndUndelegate, wait for undelegation, Withdraw x2; prints signatures and CUs
#
# Cost (payer, at 6960 lamports per byte incl. the 128-byte overhead): program data account
# ~0.20 SOL (29 KB, reclaimable with `solana program close`), state ~0.006 SOL, mint + 2 token
# accounts ~0.0055 SOL, delegation session fee 0.003 SOL (kept by the fee vaults), ~60 base
# transactions ~0.0003 SOL. About 0.22 SOL in total, ~0.01 SOL of it not recoverable.
#
# env: PAYER_KEYPAIR (default ~/.config/solana/id.json; also the upgrade authority),
#      RPC_URL (default https://rpc.magicblock.app/devnet; the public devnet RPC rate-limits the status polling),
#      ER_RPC_URL (default https://devnet-as.magicblock.app),
#      VALIDATOR (default MAS1Dt9qreoRMQ14YQuhg8UTZMMzDdKhmkZMECCzk57, the devnet-as identity)
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."

if [[ ${DEVNET_CONFIRM:-} != yes ]]; then
  echo "refusing to spend devnet SOL: set DEVNET_CONFIRM=yes" >&2
  exit 2
fi
payer=${PAYER_KEYPAIR:-$HOME/.config/solana/id.json}
rpc=${RPC_URL:-https://rpc.magicblock.app/devnet}
er_rpc=${ER_RPC_URL:-https://devnet-as.magicblock.app}
validator=${VALIDATOR:-MAS1Dt9qreoRMQ14YQuhg8UTZMMzDdKhmkZMECCzk57}
sol=(--url "$rpc" --keypair "$payer")
out=build/devnet   # gitignored
mkdir -p "$out"

pnpm -C ts install --frozen-lockfile
lake build MagicExamples
lake exe magic-build MagicExamples.Vault MagicExamples.Vault.entrypoint build/vault.so --require-certified
local_sha=$(sha256sum build/vault.so | cut -d' ' -f1)
echo "payer $(solana-keygen pubkey "$payer"), balance $(solana balance "${sol[@]}")"

prog_kp=$out/vault-program-keypair.json
[[ -f $prog_kp ]] || solana-keygen new --no-bip39-passphrase --silent --outfile "$prog_kp"
program=$(solana-keygen pubkey "$prog_kp")
solana program deploy "${sol[@]}" --program-id "$prog_kp" build/vault.so

solana program dump --url "$rpc" "$program" "$out/vault-dump.so"
size=$(stat -c %s build/vault.so)
cmp -n "$size" build/vault.so "$out/vault-dump.so"
if [[ -n $(tail -c +"$((size + 1))" "$out/vault-dump.so" | tr -d '\0') ]]; then
  echo "deployed program differs from build/vault.so" >&2
  exit 1
fi
echo "deployed $program = build/vault.so (sha256 $local_sha)"

mint_kp=$out/mint-keypair.json
vault_kp=$out/vault-token-keypair.json
solana-keygen new --no-bip39-passphrase --silent --force --outfile "$mint_kp"
solana-keygen new --no-bip39-passphrase --silent --force --outfile "$vault_kp"
mint=$(solana-keygen pubkey "$mint_kp")
spl=(--url "$rpc" --fee-payer "$payer")
spl-token create-token "${spl[@]}" --mint-authority "$(solana-keygen pubkey "$payer")" --decimals 0 "$mint_kp"
payer_pk=$(solana-keygen pubkey "$payer")
spl-token create-account "${spl[@]}" --owner "$payer_pk" "$mint"
user_ata=$(spl-token address --url "$rpc" --token "$mint" --owner "$payer_pk" --verbose | awk '/^Associated token address/ {print $4}')
spl-token mint "${spl[@]}" --mint-authority "$payer" "$mint" 1001 "$user_ata"
state=$(solana find-program-derived-address "$program" string:state "pubkey:$mint" "pubkey:$validator")
authority=$(solana find-program-derived-address "$program" string:auth "pubkey:$state")
spl-token create-account "${spl[@]}" --owner "$authority" "$mint" "$vault_kp"

RPC_URL=$rpc ER_RPC_URL=$er_rpc PAYER_KEYPAIR=$(realpath "$payer") PROGRAM_ID=$program MINT=$mint \
  VAULT=$(solana-keygen pubkey "$vault_kp") USER_ATA=$user_ata VALIDATOR=$validator \
  node ts/scripts/devnet-lifecycle.ts | tee "$out/lifecycle.log"
echo "program $program, build sha256 $local_sha; log in $out/lifecycle.log"
echo "reclaim the program rent with: solana program close $program --bypass-warning ${sol[*]}"
