/-
  MagicCLOB.Config
  `ClobConfig`: the one instance a CLOB program declares. Every capacity and the PDA seed tag come
  from it; the lean-svm compiler specializes each handler to the instance, so all of them become
  immediates in the compiled program.

  ```lean
  scoped instance config : ClobConfig :=
    { maxTraders := 8, maxOrders := 16, maxOrdersPerTrader := 6, tag := 0x626f6c63 }  -- "clob"
  ```

  `wf` is discharged by `decide` when the instance is declared, so an out-of-range config (e.g.
  256 traders, or a market over 10,240 bytes) fails to elaborate.
-/
namespace MagicSVM.Clob

/-- Bounds every config must satisfy:
    - `maxTraders ≤ 255`: order records store the trader index in one byte;
    - `0 < maxOrdersPerTrader ≤ maxOrders`;
    - the market (`128 + 64 * maxTraders + 40 * maxOrders` bytes) fits Solana's 10,240-byte
      per-instruction growth cap, which the undelegate callback needs to recreate it. -/
abbrev ClobWF (maxTraders maxOrders maxOrdersPerTrader : UInt64) : Prop :=
  maxTraders.toNat ≤ 255 ∧ 0 < maxOrdersPerTrader.toNat ∧
    maxOrdersPerTrader.toNat ≤ maxOrders.toNat ∧ 128 + 64 * maxTraders.toNat + 40 * maxOrders.toNat ≤ 10240

class ClobConfig where
  maxTraders : UInt64
  maxOrders : UInt64
  maxOrdersPerTrader : UInt64
  /-- First PDA seed: 4 bytes, little-endian (`0x626f6c63` = `"clob"`). -/
  tag : UInt32
  wf : ClobWF maxTraders maxOrders maxOrdersPerTrader := by decide

variable [cfg : ClobConfig]

abbrev MAX_TRADERS : UInt64 := cfg.maxTraders
abbrev MAX_ORDERS : UInt64 := cfg.maxOrders
abbrev MAX_ORDERS_PER_TRADER : UInt64 := cfg.maxOrdersPerTrader
abbrev TAG : UInt32 := cfg.tag

end MagicSVM.Clob
