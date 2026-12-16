/-
  MagicCLOB.Proofs.Config
  What `ClobConfig.wf` buys: the layout arithmetic in `UInt64` does not wrap, the market fits the
  10,240-byte cap, and trader indices survive the one-byte store in order records.
-/
import MagicCLOB.Layout

open LeanSVM

namespace MagicSVM.Clob.Proofs

variable [cfg : ClobConfig]

/-- The market size computed in `UInt64` equals the `Nat` formula, and is at most 10,240. -/
theorem marketSize_toNat :
    marketSize.toNat = 256 + 64 * MAX_TRADERS.toNat + 40 * MAX_ORDERS.toNat ∧ marketSize.toNat ≤ 10240 := by
  obtain ⟨ht, -, -, hs⟩ := cfg.wf
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n256 : (256 : UInt64).toNat = 256 := rfl
  have e1 : (cfg.maxTraders * 64).toNat = cfg.maxTraders.toNat * 64 := by
    rw [UInt64.toNat_mul, n64]; exact Nat.mod_eq_of_lt (by change _ < 2 ^ 64; omega)
  have e2 : (cfg.maxOrders * 40).toNat = cfg.maxOrders.toNat * 40 := by
    rw [UInt64.toNat_mul, n40]; exact Nat.mod_eq_of_lt (by change _ < 2 ^ 64; omega)
  have e3 : (256 + cfg.maxTraders * 64).toNat = 256 + cfg.maxTraders.toNat * 64 := by
    rw [UInt64.toNat_add, e1, n256]; exact Nat.mod_eq_of_lt (by change _ < 2 ^ 64; omega)
  have e4 : (256 + cfg.maxTraders * 64 + cfg.maxOrders * 40).toNat =
      256 + cfg.maxTraders.toNat * 64 + cfg.maxOrders.toNat * 40 := by
    rw [UInt64.toNat_add, e2, e3]; exact Nat.mod_eq_of_lt (by change _ < 2 ^ 64; omega)
  change (256 + cfg.maxTraders * 64 + cfg.maxOrders * 40).toNat = _ ∧
    (256 + cfg.maxTraders * 64 + cfg.maxOrders * 40).toNat ≤ 10240
  rw [e4]
  exact ⟨by change _ = 256 + 64 * cfg.maxTraders.toNat + 40 * cfg.maxOrders.toNat; omega, by omega⟩

/-- Every order slot below `MAX_ORDERS` lies inside the market. -/
theorem order_slot_in_bounds (idx : UInt64) (h : idx < MAX_ORDERS) :
    ORDER_BASE.toNat + idx.toNat * 40 + 40 ≤ marketSize.toNat := by
  have hi := UInt64.lt_iff_toNat_lt.mp h
  obtain ⟨hm, -⟩ := marketSize_toNat (cfg := cfg)
  obtain ⟨ht, -⟩ := cfg.wf
  have hb : ORDER_BASE.toNat = 256 + 64 * cfg.maxTraders.toNat := by
    change (256 + cfg.maxTraders * 64).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_mul, show (64 : UInt64).toNat = 64 from rfl,
      show (256 : UInt64).toNat = 256 from rfl, Nat.mod_eq_of_lt (by omega : cfg.maxTraders.toNat * 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hb, hm]
  change _ ≤ 256 + 64 * cfg.maxTraders.toNat + 40 * cfg.maxOrders.toNat
  change idx.toNat < cfg.maxOrders.toNat at hi
  omega

/-- The `takerIdx.toUInt8` store in `processPlaceOrder` is lossless: any index below
    `MAX_TRADERS` (≤ 255) round-trips through `UInt8`. -/
theorem traderIdx_toUInt8_roundtrip (idx : UInt64) (h : idx < MAX_TRADERS) :
    idx.toUInt8.toUInt64 = idx := by
  obtain ⟨ht, -⟩ := cfg.wf
  have hi := UInt64.lt_iff_toNat_lt.mp h
  have hmt : MAX_TRADERS.toNat = cfg.maxTraders.toNat := rfl
  apply UInt64.toNat_inj.mp
  simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  omega

omit cfg in
/-- A 256-trader config violates `wf` (trader indices would not fit a byte). -/
theorem wf_rejects_256_traders : ¬ ClobWF 256 16 6 := by decide

omit cfg in
/-- A config whose market exceeds 10,240 bytes violates `wf`. -/
theorem wf_rejects_oversized_market : ¬ ClobWF 64 160 16 := by decide

/-- error: could not synthesize default value for field 'wf' of 'MagicSVM.Clob.ClobConfig' using tactics
---
error: Tactic `decide` proved that the proposition
  ClobWF 256 16 6
is false -/
#guard_msgs in
example : ClobConfig := { maxTraders := 256, maxOrders := 16, maxOrdersPerTrader := 6, tag := 0 }

end MagicSVM.Clob.Proofs
