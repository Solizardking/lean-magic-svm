/**
 * `@solana/kit` adapter: kit instructions, PDA derivation, market fetching and ER-aware sending.
 * Import from `@magicblock-labs/lean-magic-svm/kit`; the core entry has no runtime dependencies.
 */
import {
  AccountRole,
  type Address,
  type FullySignedTransaction,
  type GetAccountInfoApi,
  type Instruction,
  type ProgramDerivedAddress,
  type Rpc,
  type SendTransactionApi,
  type Signature,
  type Transaction,
  address,
  fetchEncodedAccount,
  getBase64EncodedWireTransaction,
  getProgramDerivedAddress,
} from "@solana/kit";
import type { AddressInput } from "./bytes.js";
import { type ClobInstruction, type ClobLayout, type Market, decodeMarket, delegate, initMarket, marketSeeds } from "./clob.js";
import {
  DELEGATION_PROGRAM,
  bufferSeeds,
  delegationMetadataSeeds,
  delegationRecordSeeds,
  undelegateBufferSeeds,
} from "./magic.js";

/** Convert a core instruction (any builder in the root entry) to a kit `Instruction`. */
export function toKitInstruction(ix: ClobInstruction): Instruction {
  return {
    programAddress: address(ix.programAddress),
    accounts: ix.accounts.map((a) => ({
      address: address(a.address),
      role: a.isSigner
        ? a.isWritable ? AccountRole.WRITABLE_SIGNER : AccountRole.READONLY_SIGNER
        : a.isWritable ? AccountRole.WRITABLE : AccountRole.READONLY,
    })),
    data: ix.data,
  };
}

const pda = (programAddress: string, seeds: Uint8Array[]) =>
  getProgramDerivedAddress({ programAddress: address(programAddress), seeds });

/** Market PDA `[tag, authority]` under the CLOB program. */
export const findMarketPda = (programId: Address, layout: ClobLayout, authority: AddressInput): Promise<ProgramDerivedAddress> =>
  pda(programId, marketSeeds(layout, authority));
/** Delegate buffer `["buffer", pda]` under the owner program. */
export const findBufferPda = (programId: Address, delegated: AddressInput) => pda(programId, bufferSeeds(delegated));
export const findDelegationRecordPda = (delegated: AddressInput) => pda(DELEGATION_PROGRAM, delegationRecordSeeds(delegated));
export const findDelegationMetadataPda = (delegated: AddressInput) => pda(DELEGATION_PROGRAM, delegationMetadataSeeds(delegated));
/** Undelegate buffer `["undelegate-buffer", pda]` under the delegation program (signs the callback). */
export const findUndelegateBufferPda = (delegated: AddressInput) => pda(DELEGATION_PROGRAM, undelegateBufferSeeds(delegated));

/** `initMarket` with the market PDA and canonical bump derived from `payer` (the authority). */
export async function getInitMarketInstruction(a: { programId: Address; layout: ClobLayout; payer: Address }): Promise<Instruction> {
  const [market, bump] = await findMarketPda(a.programId, a.layout, a.payer);
  return toKitInstruction(initMarket({ programId: a.programId, payer: a.payer, market, bump }));
}

/** `delegate` with the buffer and delegation record / metadata PDAs derived. */
export async function getDelegateInstruction(a: {
  programId: Address; payer: Address; market: Address; validator?: Address | null;
}): Promise<Instruction> {
  const [[buffer], [delegationRecord], [delegationMetadata]] = await Promise.all([
    findBufferPda(a.programId, a.market),
    findDelegationRecordPda(a.market),
    findDelegationMetadataPda(a.market),
  ]);
  return toKitInstruction(delegate({ ...a, buffer, delegationRecord, delegationMetadata }));
}

/** Fetch and decode a market. Use the ER RPC while the market is delegated. */
export async function fetchMarket(rpc: Rpc<GetAccountInfoApi>, layout: ClobLayout, market: Address): Promise<Market> {
  const account = await fetchEncodedAccount(rpc, market, { commitment: "confirmed" });
  if (!account.exists) throw new Error(`market ${market} not found`);
  return decodeMarket(layout, account.data);
}

/**
 * Send a signed transaction to an Ephemeral Rollup. The ER accepts transactions larger than the
 * 1232-byte base-layer limit, so this skips kit's `SendableTransaction` size check (and anything
 * like web3.js `serialize()`); the ER validator decides. Use kit's normal senders on the base layer.
 */
export function sendErTransaction(
  rpc: Rpc<SendTransactionApi>,
  transaction: Transaction & FullySignedTransaction,
  config: { skipPreflight?: boolean } = {},
): Promise<Signature> {
  return rpc.sendTransaction(getBase64EncodedWireTransaction(transaction), { ...config, encoding: "base64" }).send();
}
