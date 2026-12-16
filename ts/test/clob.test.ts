import { describe, expect, it } from "vitest";
import { cancelOrder, decodeMarket, hexToBytes, parseLayout, placeOrder, sumBalances } from "../src/index.js";
import { CONFIGS, type SnapshotSet, asVector, buildFromArgs, clobInstructions, vector } from "./vectors.js";

const toJson = (value: unknown): unknown =>
  JSON.parse(JSON.stringify(value, (_, v: unknown) => (typeof v === "bigint" ? v.toString() : v)));

describe("instruction vectors", () => {
  it("cover every op for both configs", () => {
    expect(clobInstructions.map((s) => s.config).sort()).toEqual([...CONFIGS]);
    for (const set of clobInstructions) {
      expect(new Set(set.instructions.map((v) => v.name))).toEqual(
        new Set(["initMarket", "registerDeposit", "placeOrder", "cancelOrder", "delegate", "commit", "commitAndUndelegate"]),
      );
    }
  });

  for (const set of clobInstructions) {
    set.instructions.forEach((v, i) => {
      it(`${set.config} #${i} ${v.name} encodes byte-identically`, () => {
        const ix = buildFromArgs(set.programId, v);
        expect(ix.programAddress).toBe(set.programId);
        expect(asVector(ix)).toEqual({ data: v.data, accounts: v.accounts });
      });
    });
  }

  it("rejects out-of-range integers", () => {
    const k = clobInstructions[0]!.programId;
    expect(() => placeOrder({ programId: k, trader: k, market: k, side: 0, price: 1n << 64n, qty: 1n })).toThrow(RangeError);
    expect(() => placeOrder({ programId: k, trader: k, market: k, side: 256, price: 1n, qty: 1n })).toThrow(RangeError);
    expect(() => cancelOrder({ programId: k, trader: k, market: k, orderId: -1n })).toThrow(RangeError);
  });
});

for (const config of CONFIGS) {
  describe(`${config} market decoder`, () => {
    const layout = parseLayout(vector<unknown>(`clob_layout_${config}.json`));
    const set = vector<SnapshotSet>(`clob_snapshots_${config}.json`);

    it("snapshot set matches the config", () => {
      expect(set.config).toBe(config);
      expect(set.snapshots.length).toBeGreaterThan(0);
    });

    for (const snap of set.snapshots) {
      it(`decodes ${snap.label}`, () => {
        const market = decodeMarket(layout, hexToBytes(snap.data));
        expect(toJson(market)).toEqual(snap.decoded);
      });
    }

    it("sumBalances is unchanged by placing and matching", () => {
      const totals = set.snapshots
        .filter((s) => s.label !== "initialized")
        .map((s) => sumBalances(decodeMarket(layout, hexToBytes(s.data))));
      expect(totals.length).toBeGreaterThan(1);
      for (const t of totals) expect(t).toEqual(totals[0]);
    });

    it("rejects data whose length is not marketSize", () => {
      expect(() => decodeMarket(layout, new Uint8Array(layout.marketSize - 1))).toThrow(/expects/);
      expect(() => decodeMarket(layout, new Uint8Array(layout.marketSize + 1))).toThrow(/expects/);
    });

    it("caps traders at maxTraders when numTraders is corrupted", () => {
      const data = new Uint8Array(layout.marketSize);
      new DataView(data.buffer).setBigUint64(48, 1000n, true);
      expect(decodeMarket(layout, data).traders).toHaveLength(layout.maxTraders);
    });
  });
}

describe("layout parsing", () => {
  const good = vector<Record<string, unknown>>("clob_layout_default.json");

  it("rejects a market from another config (size check)", () => {
    const large = parseLayout(vector<unknown>("clob_layout_large.json"));
    const snap = vector<SnapshotSet>("clob_snapshots_default.json").snapshots[0]!;
    expect(() => decodeMarket(large, hexToBytes(snap.data))).toThrow(/expects/);
  });

  it("rejects malformed layouts", () => {
    expect(() => parseLayout({ ...good, schema: "v0" })).toThrow(/schema/);
    expect(() => parseLayout({ ...good, marketSize: 1281 })).toThrow(/marketSize/);
    expect(() => parseLayout({ ...good, tag: "636c" })).toThrow(/tag/);
    const header = { size: 128, fields: [{ name: "bump", offset: 1, type: "u8" }] };
    expect(() => parseLayout({ ...good, header })).toThrow(/missing/);
    const overflow = { size: 128, fields: [{ name: "seq", offset: 124, type: "u64" }] };
    expect(() => parseLayout({ ...good, header: overflow })).toThrow(/overflows/);
  });
});
