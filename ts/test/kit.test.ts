import {
  AccountRole,
  type Base64EncodedWireTransaction,
  type Rpc,
  type SendTransactionApi,
  address,
  appendTransactionMessageInstruction,
  createTransactionMessage,
  generateKeyPairSigner,
  pipe,
  setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners,
  type Blockhash,
  getTransactionSize,
  isTransactionWithinSizeLimit,
} from "@solana/kit";
import { describe, expect, it } from "vitest";
import { MAGIC_CONTEXT, parseLayout, placeOrder } from "../src/index.js";
import {
  findBufferPda,
  findDelegationMetadataPda,
  findDelegationRecordPda,
  findMarketPda,
  findUndelegateBufferPda,
  getDelegateInstruction,
  getInitMarketInstruction,
  sendErTransaction,
  toKitInstruction,
} from "../src/kit.js";
import { buildFromArgs, clobInstructions, str, vector } from "./vectors.js";

const fromKit = (ix: Awaited<ReturnType<typeof getDelegateInstruction>>) => ({
  data: Buffer.from(ix.data ?? []).toString("hex"),
  accounts: (ix.accounts ?? []).map((a) => ({
    pubkey: a.address,
    isSigner: a.role === AccountRole.READONLY_SIGNER || a.role === AccountRole.WRITABLE_SIGNER,
    isWritable: a.role === AccountRole.WRITABLE || a.role === AccountRole.WRITABLE_SIGNER,
  })),
});

for (const set of clobInstructions) {
  describe(`kit adapter (${set.config})`, () => {
    const layout = parseLayout(vector<unknown>(`clob_layout_${set.config}.json`));
    const programId = address(set.programId);
    const byName = (name: string) => set.instructions.filter((v) => v.name === name);

    it("toKitInstruction keeps data, accounts and roles for every vector", () => {
      for (const v of set.instructions) {
        const ix = toKitInstruction(buildFromArgs(set.programId, v));
        expect(ix.programAddress).toBe(set.programId);
        expect(fromKit(ix)).toEqual({ data: v.data, accounts: v.accounts });
      }
    });

    it("initMarket derives the market PDA and canonical bump", async () => {
      for (const v of byName("initMarket")) {
        const ix = await getInitMarketInstruction({ programId, layout, payer: address(str(v.args, "payer")) });
        expect(fromKit(ix)).toEqual({ data: v.data, accounts: v.accounts });
      }
    });

    it("delegate derives buffer, delegation record and metadata PDAs", async () => {
      const vs = byName("delegate");
      expect(vs.length).toBeGreaterThan(0);
      for (const v of vs) {
        const validator = v.args.validator === null ? null : address(str(v.args, "validator"));
        const ix = await getDelegateInstruction({
          programId, payer: address(str(v.args, "payer")), market: address(str(v.args, "market")), validator,
        });
        expect(fromKit(ix)).toEqual({ data: v.data, accounts: v.accounts });
      }
    });

    it("PDA finders agree with the vector accounts", async () => {
      const v = byName("delegate")[0]!;
      const market = address(str(v.args, "market"));
      const [m] = await findMarketPda(programId, layout, address(str(byName("initMarket")[0]!.args, "payer")));
      expect(m).toBe(market);
      expect((await findBufferPda(programId, market))[0]).toBe(v.accounts[3]!.pubkey);
      expect((await findDelegationRecordPda(market))[0]).toBe(v.accounts[4]!.pubkey);
      expect((await findDelegationMetadataPda(market))[0]).toBe(v.accounts[5]!.pubkey);
      const [ubuf] = await findUndelegateBufferPda(market);
      expect(ubuf).not.toBe(market);
    });
  });
}

describe("sendErTransaction", () => {
  it("sends transactions over the 1232-byte base-layer limit", async () => {
    const payer = await generateKeyPairSigner();
    const set = clobInstructions[0]!;
    const big = placeOrder({ programId: set.programId, trader: payer.address, market: MAGIC_CONTEXT, side: 0, price: 1n, qty: 1n });
    big.data = new Uint8Array(1500).fill(2);
    const message = pipe(
      createTransactionMessage({ version: 0 }),
      (m) => setTransactionMessageFeePayerSigner(payer, m),
      (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: "11111111111111111111111111111111" as Blockhash, lastValidBlockHeight: 0n }, m),
      (m) => appendTransactionMessageInstruction(toKitInstruction(big), m),
    );
    const tx = await signTransactionMessageWithSigners(message);
    expect(getTransactionSize(tx)).toBeGreaterThan(1232);
    expect(isTransactionWithinSizeLimit(tx)).toBe(false);

    let sent: Base64EncodedWireTransaction | undefined;
    const rpc = {
      sendTransaction: (wire: Base64EncodedWireTransaction) => {
        sent = wire;
        return { send: async () => "sig" };
      },
    } as unknown as Rpc<SendTransactionApi>;
    await expect(sendErTransaction(rpc, tx)).resolves.toBe("sig");
    expect(Buffer.from(sent ?? "", "base64").length).toBe(getTransactionSize(tx));
  });
});
