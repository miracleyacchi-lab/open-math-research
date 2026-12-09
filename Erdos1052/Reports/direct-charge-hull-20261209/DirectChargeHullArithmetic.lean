import Mathlib

namespace ResearchVerification

/-- Arithmetic obstruction in the one-direct-five, zero-row-charge quotient. -/
theorem directChargeFiveGap (f z : ℚ)
    (hf : (64 : ℚ) / 65 < f) (hz : (64 : ℚ) / 41 ≤ z)
    (hphase : f * z = 5 / 4) : False := by
  have hp : 0 ≤ f := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hz hp
  have h₂ := mul_lt_mul_of_pos_right hf (by norm_num : (0 : ℚ) < 64 / 41)
  linarith

end ResearchVerification
#print axioms ResearchVerification.directChargeFiveGap
