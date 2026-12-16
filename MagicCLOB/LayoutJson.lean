/-
  MagicCLOB.LayoutJson
  The market layout of a `ClobConfig` as JSON (schema `magic-clob-layout/v2`, documented in
  `ts/README.md`), built from the same constants the program uses. `lake exe magic-layout` prints
  it; `MagicExamples.Clob` checks the committed `vectors/clob_layout_*.json` against it.
-/
import Lean.Data.Json
import MagicCLOB.Layout

open Lean

namespace MagicSVM.Clob

variable [ClobConfig]

private def fieldsJson (fs : List (String × UInt64 × String)) : Json :=
  toJson (fs.map fun (name, off, ty) => Json.mkObj [("name", name), ("offset", off.toNat), ("type", ty)])

private def hexByte (b : Nat) : String :=
  let d (n : Nat) := Nat.digitChar n
  String.ofList [d (b / 16), d (b % 16)]

/-- A `u32` seed as 4 little-endian bytes of hex. -/
private def hexU32 (v : UInt32) : String :=
  String.join ((List.range 4).map fun i => hexByte ((v.toNat >>> (8 * i)) % 256))

def layoutJson : Json :=
  Json.mkObj [
    ("schema", "magic-clob-layout/v2"),
    ("maxTraders", MAX_TRADERS.toNat),
    ("maxOrders", MAX_ORDERS.toNat),
    ("maxOrdersPerTrader", MAX_ORDERS_PER_TRADER.toNat),
    ("tag", hexU32 TAG),
    ("seeds", toJson ["tag", "authority"]),
    ("vaultTag", hexU32 VAULT_TAG),
    ("vaultSeeds", toJson ["vaultTag", "market"]),
    ("marketSize", marketSize.toNat),
    ("header", Json.mkObj [("size", HEADER_SIZE.toNat), ("fields", fieldsJson [
      ("initialized", offInit, "u8"), ("bump", offBump, "u8"), ("vaultBump", offVaultBump, "u8"),
      ("baseDecimals", offBaseDecimals, "u8"), ("quoteDecimals", offQuoteDecimals, "u8"),
      ("authority", offAuthority, "pubkey"),
      ("nextOrderId", offNextOrderId, "u64"), ("numTraders", offNumTraders, "u64"),
      ("totalTrades", offTotalTrades, "u64"), ("totalBaseVol", offTotalBaseVol, "u64"),
      ("totalQuoteVol", offTotalQuoteVol, "u64"), ("lastPrice", offLastPrice, "u64"),
      ("lastQty", offLastQty, "u64"), ("lastSide", offLastSide, "u8"), ("seq", offSeq, "u64"),
      ("baseMint", offBaseMint, "pubkey"), ("quoteMint", offQuoteMint, "pubkey"),
      ("baseVault", offBaseVault, "pubkey"), ("quoteVault", offQuoteVault, "pubkey")])]),
    ("trader", Json.mkObj [("base", TRADER_BASE.toNat), ("stride", TRADER_STRIDE.toNat),
      ("count", MAX_TRADERS.toNat), ("fields", fieldsJson [
      ("owner", trOffOwner, "pubkey"), ("baseFree", trOffBaseFree, "u64"),
      ("baseLocked", trOffBaseLocked, "u64"), ("quoteFree", trOffQuoteFree, "u64"),
      ("quoteLocked", trOffQuoteLocked, "u64")])]),
    ("order", Json.mkObj [("base", ORDER_BASE.toNat), ("stride", ORDER_STRIDE.toNat),
      ("count", MAX_ORDERS.toNat), ("fields", fieldsJson [
      ("active", ordOffActive, "u8"), ("side", ordOffSide, "u8"), ("traderIdx", ordOffTraderIdx, "u8"),
      ("orderId", ordOffOrderId, "u64"), ("price", ordOffPrice, "u64"),
      ("remaining", ordOffRemaining, "u64"), ("origQty", ordOffOrigQty, "u64")])])]

/-- `layoutJson`, pretty-printed with a trailing newline (the committed file format). -/
def layoutText : String := layoutJson.pretty ++ "\n"

end MagicSVM.Clob
