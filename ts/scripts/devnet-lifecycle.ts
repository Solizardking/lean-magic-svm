/**
 * Devnet lifecycle of `MagicExamples.Vault`, driven by `scripts/devnet-lifecycle.sh` (which
 * deploys the program and creates the mint and token accounts first). Self-contained: it only
 * imports `@solana/kit`, so Node runs it directly (`node scripts/devnet-lifecycle.ts`).
 *
 * Steps: Init → Deposit ×2 (claims slots 0 and 1) → Delegate (base) → Transfer (ER) → Commit (ER)
 * → CommitAndUndelegate (ER) → wait for the state to return to the program on base →
 * Withdraw both slots. Prints every signature with its compute units and checks that the vault
 * ends empty.
 *
 * Env: RPC_URL, ER_RPC_URL, PAYER_KEYPAIR (JSON byte array), PROGRAM_ID, MINT, VAULT, USER_ATA,
 * VALIDATOR (the ER validator identity; must be the one behind ER_RPC_URL).
 */
import { readFileSync } from "node:fs";
import {
  AccountRole,
  type Address,
  type Instruction,
  type KeyPairSigner,
  type ReadonlyUint8Array,
  type Rpc,
  type SolanaRpcApi,
  address,
  appendTransactionMessageInstructions,
  createKeyPairSignerFromBytes,
  createSolanaRpc,
  createTransactionMessage,
  getAddressEncoder,
  getBase64EncodedWireTransaction,
  getProgramDerivedAddress,
  getSignatureFromTransaction,
  pipe,
  setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners,
} from "@solana/kit";

const env = (name: string): string => {
  const v = process.env[name];
  if (!v) throw new Error(`missing env ${name}`);
  return v;
};

const SYSTEM = address("11111111111111111111111111111111");
const TOKEN = address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const DELEGATION = address("DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh");
const MAGIC = address("Magic11111111111111111111111111111111111111");
const MAGIC_CONTEXT = address("MagicContext1111111111111111111111111111111");
const NO_PERIODIC_COMMITS = 0xffff_ffff;

const base = createSolanaRpc(env("RPC_URL"));
const er = createSolanaRpc(env("ER_RPC_URL"));
const programId = address(env("PROGRAM_ID"));
const mint = address(env("MINT"));
const vault = address(env("VAULT"));
const userAta = address(env("USER_ATA"));
const validator = address(env("VALIDATOR"));
const payer = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(readFileSync(env("PAYER_KEYPAIR"), "utf8")) as number[]));

const enc = getAddressEncoder();
const ascii = (s: string) => new TextEncoder().encode(s);
const pda = async (program: Address, seeds: ReadonlyUint8Array[]) => (await getProgramDerivedAddress({ programAddress: program, seeds }))[0];
const u64 = (n: bigint) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, n, true); return b; };
const u32 = (n: number) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const bytes = (...parts: ReadonlyUint8Array[]) => Uint8Array.from(parts.flatMap((p) => [...p]));

const state = await pda(programId, [ascii("state"), enc.encode(mint), enc.encode(validator)]);
const authority = await pda(programId, [ascii("auth"), enc.encode(state)]);

const ix = (data: Uint8Array, accounts: [Address, AccountRole][]): Instruction => ({
  programAddress: programId,
  accounts: accounts.map(([a, role]) => ({ address: a, role })),
  data,
});
const { READONLY: R, WRITABLE: W, READONLY_SIGNER: RS, WRITABLE_SIGNER: WS } = AccountRole;
const amountIx = (op: number, slot: number, amount: bigint, extra: [Address, AccountRole][]) =>
  ix(bytes(Uint8Array.of(op, slot), u64(amount)), [[payer.address, RS], [state, W], [userAta, W], [vault, W], [mint, R], [TOKEN, R], ...extra]);
const commitIx = (undelegate: boolean) =>
  ix(Uint8Array.of(undelegate ? 6 : 5), [[payer.address, WS], [MAGIC, R], [MAGIC_CONTEXT, W], [state, W]]);

const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const rows: { step: string; layer: string; signature: string; cu: string }[] = [];

/** Sign, send (no preflight on the ER: it takes transactions over 1232 bytes), confirm, and record CUs. */
async function send(rpc: Rpc<SolanaRpcApi>, layer: string, step: string, ixs: Instruction[], signer: KeyPairSigner = payer) {
  const { value: blockhash } = await rpc.getLatestBlockhash().send();
  const tx = await pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayerSigner(signer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(blockhash, m),
    (m) => appendTransactionMessageInstructions(ixs, m),
    (m) => signTransactionMessageWithSigners(m),
  );
  const signature = getSignatureFromTransaction(tx);
  await rpc.sendTransaction(getBase64EncodedWireTransaction(tx), { encoding: "base64", skipPreflight: layer === "ER" }).send();
  for (let i = 0; i < 60; i++) {
    const { value: [status] } = await rpc.getSignatureStatuses([signature]).send();
    if (status?.err) throw new Error(`${step} failed: ${JSON.stringify(status.err, (_, v: unknown) => (typeof v === "bigint" ? v.toString() : v))}`);
    if (status?.confirmationStatus === "confirmed" || status?.confirmationStatus === "finalized") {
      const got = await rpc.getTransaction(signature, { maxSupportedTransactionVersion: 0, encoding: "json", commitment: "confirmed" }).send();
      rows.push({ step, layer, signature, cu: String(got?.meta?.computeUnitsConsumed ?? "?") });
      console.log(`${layer} ${step}: ${signature}`);
      return;
    }
    await sleep(1000);
  }
  throw new Error(`${step}: not confirmed after 60 s (${signature})`);
}

/** Poll `rpc` until `state` is owned by `owner` (up to `seconds`). */
async function waitForOwner(rpc: Rpc<SolanaRpcApi>, owner: Address, what: string, seconds: number) {
  for (let i = 0; i < seconds; i++) {
    const { value } = await rpc.getAccountInfo(state, { encoding: "base64" }).send();
    if (value?.owner === owner) return;
    await sleep(1000);
  }
  throw new Error(`timed out waiting for ${what}`);
}

const tokenAmount = async (account: Address) => BigInt((await base.getTokenAccountBalance(account).send()).value.amount);

console.log(`program ${programId}\nstate ${state}\nvault authority ${authority}\nvalidator ${validator}`);
await send(base, "base", "Init", [ix(bytes(Uint8Array.of(0), enc.encode(validator)), [[payer.address, WS], [state, W], [mint, R], [vault, R], [SYSTEM, R]])]);
await send(base, "base", "Deposit slot 0 (1000)", [amountIx(1, 0, 1000n, [])]);
await send(base, "base", "Deposit slot 1 (1)", [amountIx(1, 1, 1n, [])]);

const [buffer, record, metadata] = await Promise.all([
  pda(programId, [ascii("buffer"), enc.encode(state)]),
  pda(DELEGATION, [ascii("delegation"), enc.encode(state)]),
  pda(DELEGATION, [ascii("delegation-metadata"), enc.encode(state)]),
]);
await send(base, "base", "Delegate", [ix(bytes(Uint8Array.of(4), u32(NO_PERIODIC_COMMITS)), [
  [payer.address, WS], [state, W], [programId, R], [buffer, W], [record, W], [metadata, W], [SYSTEM, R], [DELEGATION, R],
])]);

// The ER clones the state when it first sees it; it is owned by the program there.
await waitForOwner(er, programId, "the ER to clone the delegated state", 60);
await send(er, "ER", "Transfer slot 0 -> 1 (250)", [ix(bytes(Uint8Array.of(3, 0, 1), u64(250n)), [[payer.address, RS], [state, W]])]);
await send(er, "ER", "Commit", [commitIx(false)]);
await send(er, "ER", "CommitAndUndelegate", [commitIx(true)]);
await waitForOwner(base, programId, "undelegation on the base layer", 180);

await send(base, "base", "Withdraw slot 0 (750)", [amountIx(2, 0, 750n, [[authority, R]])]);
await send(base, "base", "Withdraw slot 1 (251)", [amountIx(2, 1, 251n, [[authority, R]])]);
const left = await tokenAmount(vault);
if (left !== 0n) throw new Error(`vault should be empty, holds ${left}`);

console.log("\n| Step | Layer | CU | Signature |\n|---|---|---:|---|");
for (const r of rows) console.log(`| ${r.step} | ${r.layer} | ${r.cu} | ${r.signature} |`);
console.log("\nvault empty, every deposited token withdrawn");
