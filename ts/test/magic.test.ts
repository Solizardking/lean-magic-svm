import { describe, expect, it } from "vitest";
import {
  base58Decode,
  base58Encode,
  bytesToHex,
  delegateInstructionData,
  hexToBytes,
  scheduleIntentBundleData,
  undelegateCallbackData,
} from "../src/index.js";
import { vector } from "./vectors.js";

interface DelegateVector { commit_frequency_ms: number; seeds: string[]; validator: string | null; data: string }
interface IntentVector { accounts: 1 | 2 | 3; undelegate: boolean; data: string }
interface CallbackVector { seeds: string[]; data: string }

describe("MagicSVM wire vectors", () => {
  const delegates = vector<DelegateVector[]>("delegate.json");
  const intents = vector<IntentVector[]>("intent_bundle.json");
  const callbacks = vector<CallbackVector[]>("undelegate_callback.json");

  it.each(delegates.map((v, i) => [i, v] as const))("delegate #%i", (_, v) => {
    const data = delegateInstructionData({
      commitFrequencyMs: v.commit_frequency_ms,
      seeds: v.seeds.map(hexToBytes),
      validator: v.validator === null ? null : hexToBytes(v.validator),
    });
    expect(bytesToHex(data)).toBe(v.data);
  });

  it.each(intents.map((v) => [v.accounts, v.undelegate, v] as const))("intent bundle %i accounts, undelegate %s", (n, u, v) => {
    expect(bytesToHex(scheduleIntentBundleData(n, u))).toBe(v.data);
  });

  it.each(callbacks.map((v, i) => [i, v] as const))("undelegate callback #%i", (_, v) => {
    expect(bytesToHex(undelegateCallbackData(v.seeds.map(hexToBytes)))).toBe(v.data);
  });

  it("rejects out-of-spec inputs", () => {
    expect(() => delegateInstructionData({ commitFrequencyMs: 2 ** 32, seeds: [] })).toThrow(RangeError);
    expect(() => undelegateCallbackData([new Uint8Array(33)])).toThrow(RangeError);
    expect(() => scheduleIntentBundleData(4 as 3, false)).toThrow(RangeError);
  });
});

describe("base58", () => {
  it("round-trips program ids and leading zeros", () => {
    for (const s of ["11111111111111111111111111111111", "DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh", "Magic11111111111111111111111111111111111111"]) {
      expect(base58Decode(s)).toHaveLength(32);
      expect(base58Encode(base58Decode(s))).toBe(s);
    }
    expect(bytesToHex(base58Decode("MAS1Dt9qreoRMQ14YQuhg8UTZMMzDdKhmkZMECCzk57"))).toBe(
      "052a47ab837ab60c3dd89fc4c84a619e2a8c522f3f8188fee2438a58a97617b2",
    );
    expect(base58Encode(new Uint8Array(32).fill(0xc1))).toBe("E3M3d7sy8ZKivUGxBexL9wxE7ebqzGWFqkdeFMedCJFS");
    expect(() => base58Decode("0OIl")).toThrow(/base58/);
  });
});
