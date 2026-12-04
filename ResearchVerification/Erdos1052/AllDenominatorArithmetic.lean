import Mathlib

namespace ResearchVerification

/-- Exact upper bound for the refined pure path product, excluding 3. -/
theorem allDenominatorPurePathGap :
    (56 / 45 : ℚ) * (256 / 243) * (64 / 63) * (3072 / 3071) < 4 / 3 := by
  norm_num

/-- The k=3 split envelope when the tree contains neither 3 nor 7. -/
theorem allDenominatorNoSevenGap :
    (7 / 4 : ℚ) * (256 / 243) * (64 / 63) * (3072 / 3071) < 2 := by
  norm_num

/-- The k=11 split envelope when the tree may contain 3 but not 7. -/
theorem allDenominatorThreePathGap :
    (33808 / 32767 : ℚ) * (8 / 5) * (256 / 243) * (64 / 63) * (3072 / 3071) < 2 := by
  norm_num

/-- Normalized factors at effective base at least 13 are below the
abundance supplied by the fixed five-source chain. -/
theorem allDenominatorLargeBaseGap :
    (266272 / 262143 : ℚ) < 320 / 313 := by
  norm_num

/-- The sharpened split-factor envelope suffices for positive transfer. -/
theorem allDenominatorChargedRatio (r f w : ℚ)
    (hr : r ≤ 205 / 48) (hf0 : 0 ≤ f) (hf : f < 2) (hw : 5 ≤ w) :
    r * f < 2 * w := by
  calc
    r * f ≤ (205 / 48) * f := mul_le_mul_of_nonneg_right hr hf0
    _ < (205 / 48) * 2 := mul_lt_mul_of_pos_left hf (by norm_num)
    _ < 2 * w := by linarith

/-- The two fixed source roots cannot both be supplied without duplicating 7. -/
theorem allDenominatorFixedSources :
    13 ∣ (2^6 + 1 : ℕ) ∧ 41 ∣ (2^10 + 1 : ℕ) ∧
    7 ∣ (13+1 : ℕ) ∧ 7 ∣ (41+1 : ℕ) := by
  decide

end ResearchVerification

#print axioms ResearchVerification.allDenominatorPurePathGap
#print axioms ResearchVerification.allDenominatorNoSevenGap
#print axioms ResearchVerification.allDenominatorThreePathGap
#print axioms ResearchVerification.allDenominatorLargeBaseGap
#print axioms ResearchVerification.allDenominatorChargedRatio
#print axioms ResearchVerification.allDenominatorFixedSources
