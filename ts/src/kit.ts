/**
 * `@solana/kit` adapter: kit instructions, MagicSVM PDA derivation and ER-aware sending.
 * Import from `@magicblock-labs/lean-magic-svm/kit`; the core entry has no runtime dependencies.
 */
import {
  AccountRole,
  type Address,
  type FullySignedTransaction,
  type Instruction,
  type ProgramDerivedAddress,
  type Rpc,
  type SendTransactionApi,
  type Signature,
  type Transaction,
  address,
  getBase64EncodedWireTransaction,
  getProgramDerivedAddress,
} from "@solana/kit";
import type { AddressInput } from "./bytes.js";
import {
  type AccountMeta,
  DELEGATION_PROGRAM,
  type MagicInstruction,
  SYSTEM_PROGRAM,
  bufferSeeds,
  delegationMetadataSeeds,
  delegationRecordSeeds,
  undelegateBufferSeeds,
} from "./magic.js";

/** Convert a framework-neutral instruction to a kit `Instruction`. */
export function toKitInstruction(ix: MagicInstruction): Instruction {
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

const pda = (programAddress: string, seeds: Uint8Array[]): Promise<ProgramDerivedAddress> =>
  getProgramDerivedAddress({ programAddress: address(programAddress), seeds });

/** Delegate buffer `["buffer", pda]` under the owner program. */
export const findBufferPda = (programId: Address, delegated: AddressInput) => pda(programId, bufferSeeds(delegated));
export const findDelegationRecordPda = (delegated: AddressInput) => pda(DELEGATION_PROGRAM, delegationRecordSeeds(delegated));
export const findDelegationMetadataPda = (delegated: AddressInput) => pda(DELEGATION_PROGRAM, delegationMetadataSeeds(delegated));
/** Undelegate buffer `["undelegate-buffer", pda]` under the delegation program (signs the callback). */
export const findUndelegateBufferPda = (delegated: AddressInput) => pda(DELEGATION_PROGRAM, undelegateBufferSeeds(delegated));

/**
 * The eight accounts `MagicSVM.DelegateAccounts.parse` reads, in order: payer (S, W),
 * delegated PDA (W), owner program, buffer (W), delegation record (W), delegation metadata (W),
 * System program, delegation program. Put them in a program's delegate instruction.
 */
export async function getDelegateAccounts(a: { programId: Address; payer: Address; delegated: Address }): Promise<AccountMeta[]> {
  const [[buffer], [record], [metadata]] = await Promise.all([
    findBufferPda(a.programId, a.delegated),
    findDelegationRecordPda(a.delegated),
    findDelegationMetadataPda(a.delegated),
  ]);
  const meta = (addr: string, isWritable: boolean, isSigner = false): AccountMeta => ({ address: addr, isSigner, isWritable });
  return [
    meta(a.payer, true, true), meta(a.delegated, true), meta(a.programId, false), meta(buffer, true),
    meta(record, true), meta(metadata, true), meta(SYSTEM_PROGRAM, false), meta(DELEGATION_PROGRAM, false),
  ];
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
