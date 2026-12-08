import Mathlib

namespace ResearchVerification.Erdos1052

/-- Scalar aggregation used after the root-wise short relation and Cauchy–Schwarz.
    This is a research helper, not the original H2. -/
theorem weighted_root_budget (x s r L : ℝ) (hx : 0 < x) (hs : 0 ≤ s)
    (hm : 13 * x < 64 * s) (hc : s ^ 2 ≤ (3 / 2 : ℝ) * r * L) :
    x ^ 2 < 37 * r * L := by
  have hp : 0 < (64 * s - 13 * x) * (64 * s + 13 * x) :=
    mul_pos (sub_pos.mpr hm) (by linarith)
  have hr : 0 ≤ r * L := by nlinarith [sq_nonneg s]
  nlinarith only [hp, hc, hr]

#print axioms weighted_root_budget

end ResearchVerification.Erdos1052
