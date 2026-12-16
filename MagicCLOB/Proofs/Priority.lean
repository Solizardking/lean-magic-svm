/-
  MagicCLOB.Proofs.Priority
  Crossing and price-time priority, proved directly on the on-chain comparators `canMatch` and
  `isBetterMatch` (config-independent).
-/
import MagicCLOB.Engine

open LeanSVM

namespace MagicSVM.Clob.Proofs

/-- **THEOREM 8 (`canMatch_bid_iff`)** -/
theorem canMatch_bid_iff (takerPrice makerPrice : UInt64) :
    canMatch SIDE_BID takerPrice makerPrice = true ↔ makerPrice ≤ takerPrice := by
  unfold canMatch SIDE_BID
  simp

/-- **THEOREM 9 (`canMatch_ask_iff`)** -/
theorem canMatch_ask_iff (takerPrice makerPrice : UInt64) :
    canMatch SIDE_ASK takerPrice makerPrice = true ↔ makerPrice ≥ takerPrice := by
  unfold canMatch SIDE_ASK SIDE_BID
  simp

/-- **THEOREM 10 (`isBetterMatch_irrefl`)** -/
theorem isBetterMatch_irrefl (side : UInt8) (p id : UInt64) :
    isBetterMatch side p id p id = false := by
  unfold isBetterMatch SIDE_BID
  split <;> simp

/-- **THEOREM 11 (`isBetterMatch_trans`)** -/
theorem isBetterMatch_trans (side : UInt8) (p1 id1 p2 id2 p3 id3 : UInt64)
    (h12 : isBetterMatch side p1 id1 p2 id2 = true)
    (h23 : isBetterMatch side p2 id2 p3 id3 = true) :
    isBetterMatch side p1 id1 p3 id3 = true := by
  unfold isBetterMatch SIDE_BID at h12 h23 ⊢
  by_cases hside : (side == 0) = true
  · simp only [hside, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h12 h23 ⊢
    rcases h12 with h12p | ⟨rfl, h12i⟩
    · rcases h23 with h23p | ⟨rfl, _⟩
      · left; omega
      · left; omega
    · rcases h23 with h23p | ⟨rfl, h23i⟩
      · left; omega
      · right; exact ⟨rfl, by omega⟩
  · have hfalse : (side == 0) = false := Bool.eq_false_iff.mpr hside
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, GT.gt, UInt64.lt_iff_toNat_lt] at h12 h23 ⊢
    rcases h12 with h12p | ⟨rfl, h12i⟩
    · rcases h23 with h23p | ⟨rfl, _⟩
      · left; omega
      · left; omega
    · rcases h23 with h23p | ⟨rfl, h23i⟩
      · left; omega
      · right; exact ⟨rfl, by omega⟩

end MagicSVM.Clob.Proofs
