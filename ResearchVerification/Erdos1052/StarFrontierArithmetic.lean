import Mathlib

namespace ResearchVerification
namespace StarFrontierArithmetic

/-- Two ordinary vertices on a single leaf-to-root path. -/
theorem pair_factor_le (p q : ℝ) (hp : 1 < p) (hq : 2 * p - 1 ≤ q) :
    ((p + 1) / p) * ((q + 1) / q) ≤ (p + 1) / (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hcross : (q + 1) * (p - 1) ≤ p * q := by nlinarith
  have hquot : (q + 1) / q ≤ p / (p - 1) :=
    (div_le_div_iff₀ hq0 hp1).2 hcross
  calc
    _ ≤ ((p + 1) / p) * (p / (p - 1)) :=
      mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = (p + 1) / (p - 1) := by
      field_simp [ne_of_gt hp0, ne_of_gt hp1]

/-- Reciprocal bound for a distinct sorted residue class. -/
theorem reciprocal_residue_le (m i p : ℝ) (hm : 0 < m) (hi : 0 < i)
    (hp : m * i + 1 ≤ p) : 1 / p ≤ (1 / i) / m := by
  have hmi : 0 < m * i := mul_pos hm hi
  have hp0 : 0 < p := by linarith
  have h : 1 / p ≤ 1 / (m * i) := by
    apply (div_le_div_iff₀ hp0 hmi).2
    linarith
  calc
    _ ≤ 1 / (m * i) := h
    _ = (1 / i) / m := by rw [div_div, mul_comm i m]

end StarFrontierArithmetic
end ResearchVerification

#print axioms ResearchVerification.StarFrontierArithmetic.pair_factor_le
#print axioms ResearchVerification.StarFrontierArithmetic.reciprocal_residue_le
