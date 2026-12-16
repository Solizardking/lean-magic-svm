/** Byte helpers shared by the encoders and the decoder. No runtime dependencies. */

/** A Solana address: base58 string (a `@solana/kit` `Address` works as is) or 32 raw bytes. */
export type AddressInput = string | Uint8Array;

const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const B58_INDEX = new Map([...B58].map((c, i) => [c, i]));

export function base58Encode(bytes: Uint8Array): string {
  const digits: number[] = [];
  for (const byte of bytes) {
    let carry = byte;
    for (let i = 0; i < digits.length; i++) {
      carry += (digits[i] ?? 0) << 8;
      digits[i] = carry % 58;
      carry = Math.floor(carry / 58);
    }
    for (; carry > 0; carry = Math.floor(carry / 58)) digits.push(carry % 58);
  }
  let out = "";
  for (let i = 0; i < bytes.length && bytes[i] === 0; i++) out += "1";
  for (let i = digits.length - 1; i >= 0; i--) out += B58[digits[i] ?? 0];
  return out;
}

export function base58Decode(text: string): Uint8Array {
  const bytes: number[] = [];
  for (const char of text) {
    let carry = B58_INDEX.get(char);
    if (carry === undefined) throw new Error(`invalid base58 character ${JSON.stringify(char)}`);
    for (let i = 0; i < bytes.length; i++) {
      carry += (bytes[i] ?? 0) * 58;
      bytes[i] = carry & 0xff;
      carry >>= 8;
    }
    for (; carry > 0; carry >>= 8) bytes.push(carry & 0xff);
  }
  for (let i = 0; i < text.length && text[i] === "1"; i++) bytes.push(0);
  return Uint8Array.from(bytes.reverse());
}

/** 32 address bytes from a base58 string or a byte array. */
export function addressBytes(addr: AddressInput): Uint8Array {
  const bytes = typeof addr === "string" ? base58Decode(addr) : addr;
  if (bytes.length !== 32) throw new Error(`address must be 32 bytes, got ${bytes.length}`);
  return bytes;
}

/** Canonical base58 form of an address (validates length). */
export function addressString(addr: AddressInput): string {
  return base58Encode(addressBytes(addr));
}

export function hexToBytes(hex: string): Uint8Array {
  if (hex.length % 2 !== 0 || !/^[0-9a-fA-F]*$/.test(hex)) throw new Error(`invalid hex ${JSON.stringify(hex)}`);
  return Uint8Array.from(hex.match(/../g) ?? [], (h) => parseInt(h, 16));
}

export function bytesToHex(bytes: Uint8Array): string {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

export function concatBytes(...parts: Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let offset = 0;
  for (const p of parts) {
    out.set(p, offset);
    offset += p.length;
  }
  return out;
}

function uintLE(width: number, value: bigint | number, name: string): Uint8Array {
  const v = BigInt(value);
  if (v < 0n || v >= 1n << BigInt(8 * width)) throw new RangeError(`${name} out of range for u${8 * width}: ${v}`);
  const out = new Uint8Array(width);
  for (let i = 0; i < width; i++) out[i] = Number((v >> BigInt(8 * i)) & 0xffn);
  return out;
}

export const u8 = (v: number, name = "value") => uintLE(1, v, name);
export const u32 = (v: bigint | number, name = "value") => uintLE(4, v, name);
export const u64 = (v: bigint | number, name = "value") => uintLE(8, v, name);

/** Borsh `Vec<Vec<u8>>` (u32 lengths). */
export function borshSeeds(seeds: readonly Uint8Array[]): Uint8Array {
  return concatBytes(u32(seeds.length), ...seeds.flatMap((s) => [u32(s.length), s]));
}
