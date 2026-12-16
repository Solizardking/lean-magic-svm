/**
 * MagicCLOB client core: instruction builders, market seeds, and a decoder driven by the
 * `magic-clob-layout/v1` JSON that `lake exe magic-layout` emits. See `ts/README.md`.
 */
import {
  type AddressInput,
  addressBytes,
  addressString,
  base58Encode,
  concatBytes,
  hexToBytes,
  u64,
  u8,
} from "./bytes.js";
import { DELEGATION_PROGRAM, MAGIC_CONTEXT, MAGIC_PROGRAM, SYSTEM_PROGRAM } from "./magic.js";

// ---------------------------------------------------------------------------------------------
// Layout

export type FieldType = "u8" | "u64" | "pubkey";
export interface LayoutField {
  name: string;
  offset: number;
  type: FieldType;
}
export interface LayoutRecords {
  base: number;
  stride: number;
  count: number;
  fields: LayoutField[];
}
export interface ClobLayout {
  schema: "magic-clob-layout/v1";
  maxTraders: number;
  maxOrders: number;
  maxOrdersPerTrader: number;
  /** 4 bytes, hex: the first market PDA seed. */
  tag: string;
  seeds: string[];
  marketSize: number;
  header: { size: number; fields: LayoutField[] };
  trader: LayoutRecords;
  order: LayoutRecords;
}

const FIELD_SIZE: Record<FieldType, number> = { u8: 1, u64: 8, pubkey: 32 };

// Fields the client relies on; offsets always come from the layout.
const HEADER = {
  initialized: "u8", bump: "u8", authority: "pubkey", nextOrderId: "u64", numTraders: "u64",
  totalTrades: "u64", totalBaseVol: "u64", totalQuoteVol: "u64", lastPrice: "u64", lastQty: "u64",
  lastSide: "u8", seq: "u64",
} as const;
const TRADER = { owner: "pubkey", baseFree: "u64", baseLocked: "u64", quoteFree: "u64", quoteLocked: "u64" } as const;
const ORDER = {
  active: "u8", side: "u8", traderIdx: "u8", orderId: "u64", price: "u64", remaining: "u64", origQty: "u64",
} as const;

type Spec = Readonly<Record<string, FieldType>>;
type Decoded<S extends Spec> = {
  -readonly [K in keyof S]: S[K] extends "u8" ? number : S[K] extends "u64" ? bigint : string;
};

export type Trader = Decoded<typeof TRADER>;
export type Order = Omit<Decoded<typeof ORDER>, "active"> & { slot: number };
export type Market = Omit<Decoded<typeof HEADER>, "initialized"> & {
  initialized: boolean;
  /** The first `min(numTraders, maxTraders)` trader records, in index order. */
  traders: Trader[];
  /** Resting orders (`active == 1`), in slot order. */
  orders: Order[];
};

const isObj = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v);
const isUint = (v: unknown): v is number => typeof v === "number" && Number.isSafeInteger(v) && v >= 0;
const isFieldType = (v: unknown): v is FieldType => v === "u8" || v === "u64" || v === "pubkey";

function parseFields(v: unknown, size: number, spec: Spec, where: string): LayoutField[] {
  if (!Array.isArray(v)) throw new Error(`layout: ${where}.fields must be an array`);
  const fields = v.map((f: unknown): LayoutField => {
    if (!isObj(f) || typeof f.name !== "string" || !isUint(f.offset) || !isFieldType(f.type)) {
      throw new Error(`layout: bad field in ${where}: ${JSON.stringify(f)}`);
    }
    const field: LayoutField = { name: f.name, offset: f.offset, type: f.type };
    if (field.offset + FIELD_SIZE[field.type] > size) throw new Error(`layout: ${where}.${field.name} overflows its record`);
    return field;
  });
  for (const [name, type] of Object.entries(spec)) {
    if (!fields.some((f) => f.name === name && f.type === type)) throw new Error(`layout: ${where}.${name} (${type}) missing`);
  }
  return fields;
}

function parseRecords(v: unknown, spec: Spec, where: string): LayoutRecords {
  if (!isObj(v) || !isUint(v.base) || !isUint(v.stride) || !isUint(v.count)) throw new Error(`layout: bad ${where}`);
  return { base: v.base, stride: v.stride, count: v.count, fields: parseFields(v.fields, v.stride, spec, where) };
}

/** Validate layout JSON (for example `JSON.parse` of `vectors/clob_layout_default.json`). */
export function parseLayout(j: unknown): ClobLayout {
  if (!isObj(j) || j.schema !== "magic-clob-layout/v1") throw new Error("layout: schema must be magic-clob-layout/v1");
  const { maxTraders, maxOrders, maxOrdersPerTrader, marketSize, tag, seeds, header } = j;
  if (!isUint(maxTraders) || !isUint(maxOrders) || !isUint(maxOrdersPerTrader) || !isUint(marketSize)) {
    throw new Error("layout: maxTraders / maxOrders / maxOrdersPerTrader / marketSize must be integers");
  }
  if (typeof tag !== "string" || hexToBytes(tag).length !== 4) throw new Error("layout: tag must be 4 bytes of hex");
  if (!Array.isArray(seeds) || !seeds.every((s) => s === "tag" || s === "authority")) throw new Error("layout: bad seeds");
  if (!isObj(header) || !isUint(header.size)) throw new Error("layout: bad header");
  const layout: ClobLayout = {
    schema: "magic-clob-layout/v1",
    maxTraders, maxOrders, maxOrdersPerTrader, marketSize, tag, seeds,
    header: { size: header.size, fields: parseFields(header.fields, header.size, HEADER, "header") },
    trader: parseRecords(j.trader, TRADER, "trader"),
    order: parseRecords(j.order, ORDER, "order"),
  };
  const { trader, order } = layout;
  if (trader.count !== maxTraders || order.count !== maxOrders) throw new Error("layout: record counts disagree with max*");
  if (header.size > trader.base || trader.base + trader.count * trader.stride > order.base ||
      order.base + order.count * order.stride !== marketSize) {
    throw new Error("layout: sections overlap or do not end at marketSize");
  }
  return layout;
}

function readRecord<S extends Spec>(view: DataView, bytes: Uint8Array, base: number, fields: LayoutField[], spec: S): Decoded<S> {
  const out: Record<string, number | bigint | string> = {};
  for (const [name, type] of Object.entries(spec)) {
    const f = fields.find((x) => x.name === name && x.type === type);
    if (!f) throw new Error(`layout: field ${name} (${type}) missing`);
    const at = base + f.offset;
    out[name] =
      type === "u8" ? view.getUint8(at) : type === "u64" ? view.getBigUint64(at, true) : base58Encode(bytes.subarray(at, at + 32));
  }
  return out as Decoded<S>; // every key of `spec` was written with its declared type above
}

/** Decode raw market account data for any `ClobConfig`, driven by `layout`. */
export function decodeMarket(layout: ClobLayout, data: Uint8Array): Market {
  if (data.length !== layout.marketSize) {
    throw new Error(`market data is ${data.length} bytes, layout expects ${layout.marketSize}`);
  }
  const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const { initialized, ...header } = readRecord(view, data, 0, layout.header.fields, HEADER);
  const { trader, order } = layout;

  const traders: Trader[] = [];
  const numTraders = header.numTraders < BigInt(trader.count) ? Number(header.numTraders) : trader.count;
  for (let i = 0; i < numTraders; i++) {
    traders.push(readRecord(view, data, trader.base + i * trader.stride, trader.fields, TRADER));
  }

  const orders: Order[] = [];
  for (let slot = 0; slot < order.count; slot++) {
    const { active, ...o } = readRecord(view, data, order.base + slot * order.stride, order.fields, ORDER);
    if (active === 1) orders.push({ slot, ...o });
  }

  return { initialized: initialized === 1, ...header, traders, orders };
}

/** Per-asset totals of `free + locked` over the decoded traders (invariant under trading). */
export function sumBalances(market: Market): { base: bigint; quote: bigint } {
  let base = 0n;
  let quote = 0n;
  for (const t of market.traders) {
    base += t.baseFree + t.baseLocked;
    quote += t.quoteFree + t.quoteLocked;
  }
  return { base, quote };
}

/** Market PDA seeds in `layout.seeds` order (`[tag, authority]`) under the CLOB program. */
export function marketSeeds(layout: ClobLayout, authority: AddressInput): Uint8Array[] {
  return layout.seeds.map((s) => (s === "tag" ? hexToBytes(layout.tag) : addressBytes(authority)));
}

// ---------------------------------------------------------------------------------------------
// Instructions

export const ClobOp = {
  initMarket: 0,
  registerDeposit: 1,
  placeOrder: 2,
  cancelOrder: 3,
  delegate: 4,
  commit: 5,
  commitAndUndelegate: 6,
} as const;

export const SIDE_BID = 0;
export const SIDE_ASK = 1;

export interface AccountMeta {
  address: string;
  isSigner: boolean;
  isWritable: boolean;
}
/** Framework-neutral instruction; `@solana/kit` users convert with `toKitInstruction` from `./kit`. */
export interface ClobInstruction {
  programAddress: string;
  accounts: AccountMeta[];
  data: Uint8Array;
}

type U64 = bigint | number;
const signer = (a: AddressInput, isWritable: boolean): AccountMeta => ({ address: addressString(a), isSigner: true, isWritable });
const acct = (a: AddressInput, isWritable: boolean): AccountMeta => ({ address: addressString(a), isSigner: false, isWritable });
const ix = (programId: AddressInput, accounts: AccountMeta[], ...data: Uint8Array[]): ClobInstruction => ({
  programAddress: addressString(programId),
  accounts,
  data: concatBytes(...data),
});

/** Op 0 (base layer). `bump` is the canonical bump of the market PDA. */
export function initMarket(a: { programId: AddressInput; payer: AddressInput; market: AddressInput; bump: number }) {
  return ix(a.programId, [signer(a.payer, true), acct(a.market, true), acct(SYSTEM_PROGRAM, false)], u8(ClobOp.initMarket), u8(a.bump, "bump"));
}

/** Op 1 (base or ER): authority-only ledger credit; registers `trader` if new. */
export function registerDeposit(a: {
  programId: AddressInput; authority: AddressInput; market: AddressInput; trader: AddressInput; base: U64; quote: U64;
}) {
  return ix(
    a.programId,
    [signer(a.authority, false), acct(a.market, true), acct(a.trader, false)],
    u8(ClobOp.registerDeposit), u64(a.base, "base"), u64(a.quote, "quote"),
  );
}

/** Op 2 (base or ER). `side`: 0 bid, 1 ask. */
export function placeOrder(a: { programId: AddressInput; trader: AddressInput; market: AddressInput; side: number; price: U64; qty: U64 }) {
  return ix(
    a.programId,
    [signer(a.trader, false), acct(a.market, true)],
    u8(ClobOp.placeOrder), u8(a.side, "side"), u64(a.price, "price"), u64(a.qty, "qty"),
  );
}

/** Op 3 (base or ER): cancel one of the signer's resting orders. */
export function cancelOrder(a: { programId: AddressInput; trader: AddressInput; market: AddressInput; orderId: U64 }) {
  return ix(a.programId, [signer(a.trader, false), acct(a.market, true)], u8(ClobOp.cancelOrder), u64(a.orderId, "orderId"));
}

/**
 * Op 4 (base layer): delegate the market. `buffer` is `["buffer", market]` under the program;
 * `delegationRecord` / `delegationMetadata` are under the delegation program (see `./kit` for
 * derivation). `validator` is optional.
 */
export function delegate(a: {
  programId: AddressInput; payer: AddressInput; market: AddressInput; buffer: AddressInput;
  delegationRecord: AddressInput; delegationMetadata: AddressInput; validator?: AddressInput | null;
}) {
  const validator = a.validator == null ? u8(0) : concatBytes(u8(1), addressBytes(a.validator));
  return ix(
    a.programId,
    [
      signer(a.payer, true), acct(a.market, true), acct(a.programId, false), acct(a.buffer, true),
      acct(a.delegationRecord, true), acct(a.delegationMetadata, true), acct(SYSTEM_PROGRAM, false),
      acct(DELEGATION_PROGRAM, false),
    ],
    u8(ClobOp.delegate), validator,
  );
}

const magicAccounts = (payer: AddressInput, market: AddressInput) => [
  signer(payer, true), acct(market, true), acct(MAGIC_PROGRAM, false), acct(MAGIC_CONTEXT, true),
];

/** Op 5 (ER): schedule a commit of the market. */
export function commit(a: { programId: AddressInput; payer: AddressInput; market: AddressInput }) {
  return ix(a.programId, magicAccounts(a.payer, a.market), u8(ClobOp.commit));
}

/** Op 6 (ER): schedule commit + undelegation of the market. */
export function commitAndUndelegate(a: { programId: AddressInput; payer: AddressInput; market: AddressInput }) {
  return ix(a.programId, magicAccounts(a.payer, a.market), u8(ClobOp.commitAndUndelegate));
}
