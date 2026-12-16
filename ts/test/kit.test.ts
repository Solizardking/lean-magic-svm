import {
  AccountRole,
  type Base64EncodedWireTransaction,
  type Blockhash,
  type Rpc,
  type SendTransactionApi,
  address,
  appendTransactionMessageInstruction,
  createTransactionMessage,
  generateKeyPairSigner,
  getTransactionSize,
  isTransactionWithinSizeLimit,
  pipe,
  setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners,
} from "@solana/kit";
import { describe, expect, it } from "vitest";
import { type MagicInstruction, scheduleIntentBundleData } from "../src/index.js";
import { findUndelegateBufferPda, getDelegateAccounts, sendErTransaction, toKitInstruction } from "../src/kit.js";

// Reference values from the Rust harness (`magic_svm_test::counter::delegate_accounts` and
// `dlp_api` PDAs) for the counter `["counter"]` under `CounTer111…` with payer `[7; 32]`.
const PROGRAM = address("CounTer1111111111111111111111111111111111111");
const PAYER = address("US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELFx");
const COUNTER = address("Hmg2QzhtfUV19V1JA19s4JtUrD2ZKZ4ZJ2vGWZyTGi5");
const DELEGATE_ACCOUNTS: [string, boolean, boolean][] = [
  [PAYER, true, true],
  [COUNTER, false, true],
  [PROGRAM, false, false],
  ["F6CCN9MTSwh7xuYS5LraNff27XZpFDMSq8AHJcZhzsac", false, true], // buffer
  ["HrxkLVJvcZiQzScP9uft7jd5KF8zYHauqcewq3Q1dyoT", false, true], // delegation record
  ["GWuYeLaaBiRha7Kf3ZqNr5rdDXuGXNZ1XNwZTQN4Ahyf", false, true], // delegation metadata
  ["11111111111111111111111111111111", false, false],
  ["DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh", false, false],
];

describe("kit adapter", () => {
  it("getDelegateAccounts matches the Rust harness", async () => {
    const metas = await getDelegateAccounts({ programId: PROGRAM, payer: PAYER, delegated: COUNTER });
    expect(metas.map((m) => [m.address, m.isSigner, m.isWritable])).toEqual(DELEGATE_ACCOUNTS);
  });

  it("findUndelegateBufferPda matches the Rust harness", async () => {
    expect((await findUndelegateBufferPda(COUNTER))[0]).toBe("HsydjkeKcFeZ14Rpe4wGDEAQv8Nmpmr65VGiXznTW5XR");
  });

  it("toKitInstruction maps signer / writable flags to roles", () => {
    const ix: MagicInstruction = {
      programAddress: PROGRAM,
      accounts: [
        { address: PAYER, isSigner: true, isWritable: true },
        { address: COUNTER, isSigner: true, isWritable: false },
        { address: PROGRAM, isSigner: false, isWritable: true },
        { address: PAYER, isSigner: false, isWritable: false },
      ],
      data: scheduleIntentBundleData(1, false),
    };
    const kit = toKitInstruction(ix);
    expect(kit.programAddress).toBe(PROGRAM);
    expect(kit.data).toEqual(ix.data);
    expect(kit.accounts?.map((a) => a.role)).toEqual([
      AccountRole.WRITABLE_SIGNER, AccountRole.READONLY_SIGNER, AccountRole.WRITABLE, AccountRole.READONLY,
    ]);
  });
});

describe("sendErTransaction", () => {
  it("sends transactions over the 1232-byte base-layer limit", async () => {
    const payer = await generateKeyPairSigner();
    const big: MagicInstruction = {
      programAddress: PROGRAM,
      accounts: [{ address: payer.address, isSigner: true, isWritable: true }],
      data: new Uint8Array(1500).fill(2),
    };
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
