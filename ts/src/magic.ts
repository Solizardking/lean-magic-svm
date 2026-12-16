/**
 * Generic MagicSVM wire encoders for any ER program built on MagicSVM. These mirror
 * `MagicSVM/Wire.lean` and the golden vectors `vectors/{delegate,intent_bundle,undelegate_callback}.json`.
 */
import { type AddressInput, addressBytes, borshSeeds, concatBytes, u32, u64, u8 } from "./bytes.js";

export const SYSTEM_PROGRAM = "11111111111111111111111111111111";
export const DELEGATION_PROGRAM = "DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh";
export const MAGIC_PROGRAM = "Magic11111111111111111111111111111111111111";
export const MAGIC_CONTEXT = "MagicContext1111111111111111111111111111111";

export interface AccountMeta {
  address: string;
  isSigner: boolean;
  isWritable: boolean;
}

/** Framework-neutral instruction; `@solana/kit` users convert it with `toKitInstruction` from `./kit`. */
export interface MagicInstruction {
  programAddress: string;
  accounts: AccountMeta[];
  data: Uint8Array;
}

/** `u32::MAX`: no periodic commits. */
export const NO_PERIODIC_COMMITS = 0xffff_ffff;

/** Undelegate callback discriminator the delegation program sends to the owner program. */
export const UNDELEGATE_CALLBACK_DISCRIMINATOR = Uint8Array.of(196, 28, 41, 206, 48, 37, 51, 167);

const MAX_SEED_LEN = 32;
const ascii = (s: string) => Uint8Array.from(s, (c) => c.charCodeAt(0));

/** Seeds of the delegate buffer `["buffer", pda]` under the owner program. */
export const bufferSeeds = (pda: AddressInput) => [ascii("buffer"), addressBytes(pda)];
/** Seeds of the delegation record `["delegation", pda]` under the delegation program. */
export const delegationRecordSeeds = (pda: AddressInput) => [ascii("delegation"), addressBytes(pda)];
/** Seeds of the delegation metadata `["delegation-metadata", pda]` under the delegation program. */
export const delegationMetadataSeeds = (pda: AddressInput) => [ascii("delegation-metadata"), addressBytes(pda)];
/** Seeds of the undelegate buffer `["undelegate-buffer", pda]` under the delegation program. */
export const undelegateBufferSeeds = (pda: AddressInput) => [ascii("undelegate-buffer"), addressBytes(pda)];

function checkSeeds(seeds: readonly Uint8Array[]): readonly Uint8Array[] {
  for (const s of seeds) if (s.length > MAX_SEED_LEN) throw new RangeError(`seed longer than ${MAX_SEED_LEN} bytes`);
  return seeds;
}

/**
 * Delegation program `Delegate` instruction data: `0u64` discriminator + Borsh
 * `DelegateArgs { commit_frequency_ms: u32, seeds: Vec<Vec<u8>>, validator: Option<Pubkey> }`.
 */
export function delegateInstructionData(args: {
  commitFrequencyMs: number;
  seeds: readonly Uint8Array[];
  validator?: AddressInput | null;
}): Uint8Array {
  const validator = args.validator == null ? u8(0) : concatBytes(u8(1), addressBytes(args.validator));
  return concatBytes(u64(0), u32(args.commitFrequencyMs, "commitFrequencyMs"), borshSeeds(checkSeeds(args.seeds)), validator);
}

/**
 * Magic program `ScheduleIntentBundle` (bincode variant 11) data committing the accounts at
 * instruction indices `2 … accounts + 1`, optionally undelegating them; no actions.
 * Account order: payer, Magic context, then the committed accounts.
 */
export function scheduleIntentBundleData(accounts: 1 | 2 | 3, undelegate: boolean): Uint8Array {
  if (![1, 2, 3].includes(accounts)) throw new RangeError("ScheduleIntentBundle supports 1-3 accounts");
  const commitType = concatBytes(u32(0), u64(accounts), Uint8Array.from({ length: accounts }, (_, i) => i + 2));
  const intents = undelegate
    ? concatBytes(Uint8Array.of(0, 1), commitType, u32(0)) // commit: None, commit_and_undelegate: Some
    : concatBytes(Uint8Array.of(1), commitType, Uint8Array.of(0)); // commit: Some, commit_and_undelegate: None
  return concatBytes(u32(11), intents, Uint8Array.of(0, 0), u64(0));
}

/** Undelegate callback data the delegation program sends: discriminator + Borsh `Vec<Vec<u8>>` seeds. */
export function undelegateCallbackData(seeds: readonly Uint8Array[]): Uint8Array {
  return concatBytes(UNDELEGATE_CALLBACK_DISCRIMINATOR, borshSeeds(checkSeeds(seeds)));
}
