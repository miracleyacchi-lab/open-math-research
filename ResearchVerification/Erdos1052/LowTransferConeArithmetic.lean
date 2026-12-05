import Mathlib

namespace ResearchVerification

/-- Integer numerator gap with a denominator bound, in cross-multiplied form. -/
theorem lowTransferCone_integerGap (n d B : ℕ) (hnd : d < n) (hdB : d ≤ B) :
    (d : ℚ) ≤ ((n : ℚ) - d) * B := by
  have hgap : (d : ℚ) + 1 ≤ n := by
    exact_mod_cast (show d + 1 ≤ n by omega)
  have hb : (d : ℚ) ≤ B := by exact_mod_cast hdB
  have hb0 : (0 : ℚ) ≤ B := by positivity
  have hm := mul_nonneg (show (0 : ℚ) ≤ (n : ℚ) - d - 1 by linarith) hb0
  nlinarith

/-- A small correction cannot erase half of a normalized rational gap. -/
theorem lowTransferCone_normalizedGap (F U eps t : ℚ)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (het : eps ≤ t)
    (hU : 1 + 2 * t ≤ U) (hF : F * (1 + eps) = U) :
    t ≤ 2 * (F - 1) := by
  have ht : 0 ≤ t := le_trans he het
  have h : t ≤ (F - 1) * (1 + eps) := by nlinarith
  have hF0 : 0 ≤ F - 1 := by
    by_contra! hn
    have hm := mul_neg_of_neg_of_pos hn (show 0 < 1 + eps by linarith)
    linarith
  have hm := mul_nonneg hF0 (sub_nonneg.mpr he1)
  nlinarith

/-- Disjoint multiplicative abundance contributions dominate their summed surplus. -/
theorem lowTransferCone_mulSurplus (x y : ℚ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (x - 1) + (y - 1) ≤ x * y - 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

end ResearchVerification

#print axioms ResearchVerification.lowTransferCone_integerGap
#print axioms ResearchVerification.lowTransferCone_normalizedGap
#print axioms ResearchVerification.lowTransferCone_mulSurplus
