import { readFileSync } from "node:fs";
import {
  type ClobInstruction,
  bytesToHex,
  cancelOrder,
  commit,
  commitAndUndelegate,
  delegate,
  initMarket,
  placeOrder,
  registerDeposit,
} from "../src/index.js";

/** Parsed JSON from `../vectors/<name>`; callers declare the vector shape they expect. */
export function vector<T>(name: string): T {
  return JSON.parse(readFileSync(new URL(`../../vectors/${name}`, import.meta.url), "utf8")) as T;
}

export interface VectorAccount {
  pubkey: string;
  isSigner: boolean;
  isWritable: boolean;
}
export interface ClobVector {
  name: string;
  args: Record<string, string | number | null>;
  data: string;
  accounts: VectorAccount[];
}
export interface ClobVectorSet {
  config: string;
  programId: string;
  instructions: ClobVector[];
}
export interface SnapshotSet {
  config: string;
  programId: string;
  snapshots: { label: string; data: string; decoded: unknown }[];
}

export const CONFIGS = ["default", "large"] as const;
export const clobInstructions = vector<ClobVectorSet[]>("clob_instructions.json");

export function str(args: ClobVector["args"], key: string): string {
  const v = args[key];
  if (typeof v !== "string") throw new Error(`arg ${key} is not a string`);
  return v;
}

/** Build the instruction a vector describes from its `args`; PDAs come from the vector's own accounts. */
export function buildFromArgs(programId: string, v: ClobVector): ClobInstruction {
  const a = v.args;
  const account = (i: number) => {
    const acc = v.accounts[i];
    if (!acc) throw new Error(`${v.name}: no account ${i}`);
    return acc.pubkey;
  };
  switch (v.name) {
    case "initMarket":
      return initMarket({ programId, payer: str(a, "payer"), market: account(1), bump: Number(a.bump) });
    case "registerDeposit":
      return registerDeposit({
        programId, authority: str(a, "authority"), market: str(a, "market"), trader: str(a, "trader"),
        base: BigInt(str(a, "base")), quote: BigInt(str(a, "quote")),
      });
    case "placeOrder":
      return placeOrder({
        programId, trader: str(a, "trader"), market: str(a, "market"), side: Number(a.side),
        price: BigInt(str(a, "price")), qty: BigInt(str(a, "qty")),
      });
    case "cancelOrder":
      return cancelOrder({ programId, trader: str(a, "trader"), market: str(a, "market"), orderId: BigInt(str(a, "orderId")) });
    case "delegate":
      return delegate({
        programId, payer: str(a, "payer"), market: str(a, "market"), buffer: account(3),
        delegationRecord: account(4), delegationMetadata: account(5), validator: a.validator === null ? null : str(a, "validator"),
      });
    case "commit":
      return commit({ programId, payer: str(a, "payer"), market: str(a, "market") });
    case "commitAndUndelegate":
      return commitAndUndelegate({ programId, payer: str(a, "payer"), market: str(a, "market") });
    default:
      throw new Error(`unknown instruction ${v.name}`);
  }
}

export const asVector = (ix: ClobInstruction) => ({
  data: bytesToHex(ix.data),
  accounts: ix.accounts.map((m) => ({ pubkey: m.address, isSigner: m.isSigner, isWritable: m.isWritable })),
});
