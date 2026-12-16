/-
  MagicCLOB.Layout
  Market account layout. One PDA per authority: seeds `[tag (4 bytes), authority (32 bytes)]`.
  Token custody: the base and quote vaults are classic SPL token accounts owned by the vault
  authority PDA `[VAULT_TAG = "vaul" (4 bytes), market (32 bytes)]` (4 bytes because upstream's
  PDA-signed `TransferChecked` takes a 4-byte tag). That PDA never holds data, is never delegated
  and never writable; it only signs withdrawals.

    Header [0, 256) (v2):
      [0]          initialized     u8
      [1]          bump            u8
      [2]          vault_bump      u8   canonical bump of the vault authority PDA
      [3]          base_decimals   u8
      [4]          quote_decimals  u8
      [8, 40)      authority       Pubkey
      [40, 48)     next_order_id   u64
      [48, 56)     num_traders     u64
      [56, 64)     total_trades    u64
      [64, 72)     total_base_vol  u64
      [72, 80)     total_quote_vol u64
      [80, 88)     last_price      u64
      [88, 96)     last_qty        u64
      [96]         last_side       u8
      [104, 112)   seq             u64
      [128, 160)   base_mint       Pubkey
      [160, 192)   quote_mint      Pubkey
      [192, 224)   base_vault      Pubkey
      [224, 256)   quote_vault     Pubkey
    Traders [256, ORDER_BASE), maxTraders records of 64 bytes:
      [+0, +32) owner, [+32] base_free, [+40] base_locked, [+48] quote_free, [+56] quote_locked (u64)
    Orders [ORDER_BASE, marketSize), maxOrders records of 40 bytes:
      [+0] active u8, [+1] side u8 (0 bid, 1 ask), [+2] trader_idx u8,
      [+8] order_id, [+16] price, [+24] remaining, [+32] orig_qty (u64)

  All integers are little-endian. `MagicCLOB.LayoutJson` emits the same table as JSON.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import MagicCLOB.Config

open LeanSVM

namespace MagicSVM.Clob

abbrev HEADER_SIZE   : UInt64 := 256
abbrev TRADER_BASE   : UInt64 := 256
abbrev TRADER_STRIDE : UInt64 := 64
abbrev ORDER_STRIDE  : UInt64 := 40

abbrev SIDE_BID : UInt8 := 0
abbrev SIDE_ASK : UInt8 := 1

/-- Asset selector of `Deposit` / `Withdraw`. Per-asset header and trader fields are laid out so
    that the quote field is the base field plus `32 * asset` (keys) / `asset` (decimals) /
    `16 * asset` (trader free balance). -/
abbrev ASSET_BASE  : UInt8 := 0
abbrev ASSET_QUOTE : UInt8 := 1

/-- First vault authority PDA seed: `"vaul"` as a little-endian `u32`. -/
abbrev VAULT_TAG : UInt32 := 0x6c756176

abbrev offInit          : UInt64 := 0
abbrev offBump          : UInt64 := 1
abbrev offVaultBump     : UInt64 := 2
abbrev offBaseDecimals  : UInt64 := 3
abbrev offQuoteDecimals : UInt64 := 4
abbrev offAuthority     : UInt64 := 8
abbrev offNextOrderId   : UInt64 := 40
abbrev offNumTraders    : UInt64 := 48
abbrev offTotalTrades   : UInt64 := 56
abbrev offTotalBaseVol  : UInt64 := 64
abbrev offTotalQuoteVol : UInt64 := 72
abbrev offLastPrice     : UInt64 := 80
abbrev offLastQty       : UInt64 := 88
abbrev offLastSide      : UInt64 := 96
abbrev offSeq           : UInt64 := 104
abbrev offBaseMint      : UInt64 := 128
abbrev offQuoteMint     : UInt64 := 160
abbrev offBaseVault     : UInt64 := 192
abbrev offQuoteVault    : UInt64 := 224

abbrev trOffOwner       : UInt64 := 0
abbrev trOffBaseFree    : UInt64 := 32
abbrev trOffBaseLocked  : UInt64 := 40
abbrev trOffQuoteFree   : UInt64 := 48
abbrev trOffQuoteLocked : UInt64 := 56

abbrev ordOffActive    : UInt64 := 0
abbrev ordOffSide      : UInt64 := 1
abbrev ordOffTraderIdx : UInt64 := 2
abbrev ordOffOrderId   : UInt64 := 8
abbrev ordOffPrice     : UInt64 := 16
abbrev ordOffRemaining : UInt64 := 24
abbrev ordOffOrigQty   : UInt64 := 32

variable [ClobConfig]

abbrev ORDER_BASE : UInt64 := TRADER_BASE + MAX_TRADERS * TRADER_STRIDE

/-- Market account size in bytes (`1408` for 8 traders / 16 orders). -/
abbrev marketSize : UInt64 := ORDER_BASE + MAX_ORDERS * ORDER_STRIDE

@[inline] def traderPtr (market : AccountView) (idx : UInt64) : Ptr :=
  AccountView.dataPtr market + TRADER_BASE + idx * TRADER_STRIDE

@[inline] def orderPtr (market : AccountView) (idx : UInt64) : Ptr :=
  AccountView.dataPtr market + ORDER_BASE + idx * ORDER_STRIDE

/-- `market` is writable, owned by this program, exactly `marketSize` bytes and initialized.
    The size check is what rejects a market of another config. -/
@[noinline] def checkMarket (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == marketSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market offInit) == 1) Err.uninitializedAccount

end MagicSVM.Clob
