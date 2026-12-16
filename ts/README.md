# MagicCLOB TS client contract

This is the contract between the Lean program (`MagicCLOB/`, `MagicExamples/Clob.lean`) and the TS
client in `ts/`. The harness (`harness/src/clob.rs`) implements the same contract in Rust. The
vectors under `vectors/` come from harness runs against the compiled programs and settle any
ambiguity in this document.

All integers are little-endian. `u64` values are decimal strings in JSON, so JS clients should use
`bigint`. Public keys are base58 in JSON.

## Vectors

| file | contents |
| --- | --- |
| `vectors/clob_layout_default.json`, `vectors/clob_layout_large.json` | layout JSON (schema below), emitted by `lake exe magic-layout MagicExamples.Clob MagicExamples.Clob.<Default\|Large>` and checked at `lake build` |
| `vectors/clob_instructions.json` | `[{config, programId, instructions: [{name, args, data, accounts}]}]`: every instruction for both configs. `data` is hex, `accounts` is `[{pubkey, isSigner, isWritable}]` in order. `args` uses the input names below. |
| `vectors/clob_snapshots_default.json`, `vectors/clob_snapshots_large.json` | `{config, programId, snapshots: [{label, data, decoded}]}`: raw market bytes (`data`, hex) from a deterministic harness run, and the decoded JSON the TS decoder must produce (deep-equal after `JSON.parse`) |

Both example programs are the same binary specialized to different configs:

| config | maxTraders | maxOrders | maxOrdersPerTrader | tag (ASCII / hex) | marketSize | harness program id |
| --- | --- | --- | --- | --- | --- | --- |
| `default` | 8 | 16 | 6 | `clob` / `636c6f62` | 1280 | `[0xC1; 32]` |
| `large` | 64 | 128 | 16 | `clbL` / `636c624c` | 9344 | `[0xC2; 32]` |

The harness program ids are test-only; a client takes the program id as a parameter.

## Layout JSON (`magic-clob-layout/v1`)

Key order in the file is not significant.

```jsonc
{
  "schema": "magic-clob-layout/v1",
  "maxTraders": 8,            // trader record count
  "maxOrders": 16,            // order record count
  "maxOrdersPerTrader": 6,
  "tag": "636c6f62",          // 4 bytes, hex: the first PDA seed
  "seeds": ["tag", "authority"],
  "marketSize": 1280,         // = order.base + order.count * order.stride
  "header": { "size": 128, "fields": [Field, ...] },
  "trader": { "base": 128, "stride": 64, "count": 8, "fields": [Field, ...] },
  "order":  { "base": 640, "stride": 40, "count": 16, "fields": [Field, ...] }
}
// Field = { "name": string, "offset": number, "type": "u8" | "u64" | "pubkey" }
// Header offsets are from the start of account data; trader i is at trader.base + i * stride,
// order slot j at order.base + j * stride, field offsets relative to the record.
```

Fields (the same for every config):

- header: `initialized` u8 @0, `bump` u8 @1, `authority` pubkey @8, `nextOrderId` u64 @40,
  `numTraders` u64 @48, `totalTrades` u64 @56, `totalBaseVol` u64 @64, `totalQuoteVol` u64 @72,
  `lastPrice` u64 @80, `lastQty` u64 @88, `lastSide` u8 @96, `seq` u64 @104.
- trader: `owner` pubkey @0, `baseFree` u64 @32, `baseLocked` u64 @40, `quoteFree` u64 @48,
  `quoteLocked` u64 @56.
- order: `active` u8 @0 (1 = resting), `side` u8 @1 (0 bid, 1 ask), `traderIdx` u8 @2 (index into
  traders), `orderId` u64 @8, `price` u64 @16, `remaining` u64 @24, `origQty` u64 @32.

A decoder must be driven by the layout JSON (field names, offsets, counts), not by hard-coded
sizes. It should reject data whose length is not `marketSize`.

## Decoded market JSON

This is what `decoded` in the snapshot vectors holds:

```jsonc
{
  "initialized": true,               // data[0] == 1
  "bump": 255,                       // u8 fields are numbers
  "authority": "<base58>",
  "nextOrderId": "6", "numTraders": "3", "totalTrades": "3", "totalBaseVol": "16",
  "totalQuoteVol": "1628", "lastPrice": "99", "lastQty": "4", "seq": "12",   // u64 -> string
  "lastSide": 1,
  "traders": [                       // the first min(numTraders, maxTraders) records, in index order
    { "owner": "<base58>", "baseFree": "988", "baseLocked": "0", "quoteFree": "51020", "quoteLocked": "212" }
  ],
  "orders": [                        // only slots with active == 1, in slot order
    { "slot": 0, "side": 0, "traderIdx": 0, "orderId": "5", "price": "106", "remaining": "2", "origQty": "2" }
  ]
}
```

## Accounts and PDAs

- Market: `findProgramAddress([tag (4 bytes), authority (32 bytes)], programId)`. The authority is
  whoever sent `InitMarket`.
- Delegate buffer: `findProgramAddress(["buffer", market], programId)`.
- Delegation record: `findProgramAddress(["delegation", market], DELEGATION_PROGRAM)`.
- Delegation metadata: `findProgramAddress(["delegation-metadata", market], DELEGATION_PROGRAM)`.
- `DELEGATION_PROGRAM` = `DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh`,
  `MAGIC_PROGRAM` = `Magic11111111111111111111111111111111111111`,
  `MAGIC_CONTEXT` = `MagicContext1111111111111111111111111111111`,
  `SYSTEM_PROGRAM` = `11111111111111111111111111111111`.

## Instructions

The first data byte is the opcode. Flags: S = signer, W = writable, R = read-only. Account order
and flags must match exactly what `vectors/clob_instructions.json` shows.

| op | name (`vectors` name) | accounts | data | layer |
| --- | --- | --- | --- | --- |
| 0 | `initMarket` | payer (S, W), market (W), system program (R) | `[0, bump u8]` (canonical bump of the market PDA) | base |
| 1 | `registerDeposit` | authority (S, R), market (W), trader (R) | `[1, base u64, quote u64]` (17 bytes) | base or ER |
| 2 | `placeOrder` | trader (S, R), market (W) | `[2, side u8, price u64, qty u64]` (18 bytes) | base or ER |
| 3 | `cancelOrder` | trader (S, R), market (W) | `[3, orderId u64]` (9 bytes) | base or ER |
| 4 | `delegate` | payer (S, W), market (W), program id (R), buffer (W), delegation record (W), delegation metadata (W), system program (R), delegation program (R) | `[4, 0]`, or `[4, 1, validator (32 bytes)]` | base |
| 5 | `commit` | payer (S, W), market (W), Magic program (R), Magic context (W) | `[5]` | ER |
| 6 | `commitAndUndelegate` | payer (S, W), market (W), Magic program (R), Magic context (W) | `[6]` | ER |
| – | undelegate callback | market (W), buffer (S), payer (S, W), system program | `[196, 28, 41, 206, 48, 37, 51, 167]` + Borsh `Vec<Vec<u8>>` seeds | base; sent by the delegation program, never by clients |

`args` in `vectors/clob_instructions.json`: `initMarket {payer, bump}`; `registerDeposit {authority,
market, trader, base, quote}`; `placeOrder {trader, market, side, price, qty}`; `cancelOrder
{trader, market, orderId}`; `delegate {payer, market, validator | null}`; `commit` /
`commitAndUndelegate {payer, market}`.

Behaviour:

- `initMarket` creates the market (size `marketSize`, owner `programId`). Lamports already sitting
  at the address are fine.
- `registerDeposit`: the market authority only. It registers `trader` if new (up to `maxTraders`)
  and adds `base` / `quote` to its free balances. These are ledger balances, not tokens (phase 02).
  `trader` may be the authority itself.
- `placeOrder` locks `price * qty` quote (bid) or `qty` base (ask), then matches. The best price
  goes first (lowest ask for a bid, highest bid for an ask), then the lowest `orderId`. Fills execute
  at the maker's price. A bid taker gets back `fill * (price - makerPrice)`. A resting order from
  the taker that would cross is cancelled instead (self-trade prevention, cancel-maker). Any
  remainder rests if a slot is free and the trader has fewer than `maxOrdersPerTrader` orders. If
  it cannot rest, a partly filled order gets its remainder refunded and a fully unfilled order fails
  with `AccountDataTooSmall`. Order ids start at 1 and are assigned only to orders that rest.
- `cancelOrder` cancels one of the signer's resting orders and unlocks its remaining collateral.
- `delegate`: any signing payer, as in ephemeral-rollups-sdk. Delegates with seeds `[tag,
  authority]` and commit frequency `u32::MAX` (no periodic commits). Validator is optional. The
  payer funds the delegation record and metadata. On undelegation the delegation program, not this
  program, decides where those lamports go: against the devnet `dlp.so` fixture most of it is paid
  to the protocol and validator fee vaults, and the payer gets back only the remainder (possibly 0).
- `commit` / `commitAndUndelegate`: any signing payer. The program CPIs `ScheduleIntentBundle` to
  the Magic program for the one market. The ER accepts transactions over 1232 bytes, so clients
  must not reject large ER transactions client-side.
- Compute: a taker that sweeps many resting orders can exceed the default 200k CU. On the large
  config (128 orders) a full sweep uses about 336k CU, so send a compute-budget instruction with
  large takers.
- Every successful op 1-3 increments `seq`.

## Errors

The program returns Solana builtin `ProgramError`s. Clients see them as `InstructionError` names. The
raw return value is `index << 32`.

| error | index | raised when |
| --- | --- | --- |
| `InvalidArgument` | 2 | `side > 1`; `price == 0` or `qty == 0`; cancel of an unknown or inactive `orderId` |
| `InvalidInstructionData` | 3 | empty data; unknown opcode; data shorter than the op needs (`delegate` with flag ≠ 0 needs 34 bytes) |
| `InvalidAccountData` | 4 | duplicate account where a distinct one is required; market not writable; market size ≠ `marketSize` (including a market from another config); `numTraders > maxTraders` in account data; non-canonical Magic context |
| `AccountDataTooSmall` | 5 | registering past `maxTraders`; order cannot rest and nothing filled |
| `InsufficientFunds` | 6 | free balance below the amount to lock |
| `IncorrectProgramId` | 7 | wrong system / delegation / Magic program or owner-program account |
| `MissingRequiredSignature` | 8 | required signer did not sign; `registerDeposit` signer is not the authority; cancelling another trader's order |
| `AccountAlreadyInitialized` | 9 | `initMarket` on an existing account |
| `UninitializedAccount` | 10 | market `initialized != 1`; signer is not a registered trader (place / cancel) |
| `NotEnoughAccountKeys` | 11 | fewer accounts than the op needs |
| `InvalidSeeds` | 14 | market or buffer address / bump is not the canonical PDA |
| `IllegalOwner` | 18 | market not owned by the program (for example while delegated, on the base layer) |
| `ArithmeticOverflow` | 24 | `price * qty` or a balance overflows `u64` |

The delegation program's and Magic program's own errors pass through unchanged.

## ER notes for clients

- On the ER only delegated accounts are writable. Trade (ops 1-3) on the ER while the market is
  delegated. On the base layer those ops fail with `IllegalOwner` until undelegation completes.
- Use an ER-aware sender and skip web3.js `serialize()` size checks.

## Package (`@magicblock-labs/lean-magic-svm`, private)

- Root entry (no runtime deps): `parseLayout`, `decodeMarket(layout, bytes)`, `sumBalances`,
  `marketSeeds`, CLOB builders (`initMarket`, `registerDeposit`, `placeOrder`, `cancelOrder`,
  `delegate`, `commit`, `commitAndUndelegate`) returning `{programAddress, accounts, data}`, and
  generic MagicSVM encoders (`delegateInstructionData`, `scheduleIntentBundleData`,
  `undelegateCallbackData`, PDA seed helpers). `u64` inputs take `bigint`; decoded `u64` fields are
  `bigint` (JSON-stringify them as decimal strings to compare with `decoded`).
- `./kit` (`@solana/kit` ^8 peer): `toKitInstruction`, `find*Pda`, `getInitMarketInstruction`,
  `getDelegateInstruction`, `fetchMarket`, and `sendErTransaction`, which sends without kit's
  1232-byte `SendableTransaction` check.
- `pnpm -C ts typecheck && pnpm -C ts test` checks everything against `vectors/`.
