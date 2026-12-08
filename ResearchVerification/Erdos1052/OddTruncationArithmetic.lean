import Mathlib

namespace ResearchVerification.Erdos1052

/-- The first odd truncation with a single aggregate tail. -/
theorem quadratic_cut_identity (y z eps : ℚ)
    (h : y * (1 - z) = 1 + eps) :
    (y - 1 - z) * (1 - z) = z ^ 2 + eps := by
  calc
    (y - 1 - z) * (1 - z) = y * (1 - z) - 1 + z ^ 2 := by ring
    _ = z ^ 2 + eps := by rw [h]; ring

/-- Arithmetic step after the two adjacent Bonferroni bounds. -/
theorem odd_truncation_bracket (d E F R : ℚ) (hd : 0 ≤ d)
    (hlo : E - F ≤ R) (hhi : R ≤ E)
    (hcharge : (1 + d) * F ≤ d * E) :
    0 ≤ (1 + d) * R - E ∧ (1 + d) * R - E ≤ d * E := by
  have hm : 0 ≤ 1 + d := by linarith
  have hl := mul_le_mul_of_nonneg_left hlo hm
  have hu := mul_le_mul_of_nonneg_left hhi hm
  constructor <;> nlinarith only [hl, hu, hcharge]

#print axioms quadratic_cut_identity
#print axioms odd_truncation_bracket

end ResearchVerification.Erdos1052
