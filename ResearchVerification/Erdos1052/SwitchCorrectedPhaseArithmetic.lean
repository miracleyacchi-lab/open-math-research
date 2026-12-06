import Mathlib

namespace ResearchVerification.Erdos1052

/-- Arithmetic helper for a reciprocal two-sided comparison. -/
theorem switchCorrectedPhase_abs (q c : ℚ) (hc : 1 ≤ c)
    (hlo : 1 ≤ q * c) (hhi : q ≤ c) : |q - 1| ≤ c - 1 := by
  have hcpos : 0 < c := by linarith
  have hl : 2 - c ≤ q := by
    by_contra! h
    have hmul := mul_lt_mul_of_pos_right h hcpos
    nlinarith [sq_nonneg (c - 1)]
  rw [abs_le]
  constructor <;> linarith

/-- Consequence of a nonzero separation and an upper comparison. -/
theorem switchCorrectedPhase_product (r s b m : ℚ)
    (hrs : 0 ≤ r * s) (hsep : 1 ≤ r * s * b)
    (hcomp : b ≤ m) : 1 ≤ r * s * m := by
  exact le_trans hsep (mul_le_mul_of_nonneg_left hcomp hrs)

#print axioms switchCorrectedPhase_abs
#print axioms switchCorrectedPhase_product

end ResearchVerification.Erdos1052
