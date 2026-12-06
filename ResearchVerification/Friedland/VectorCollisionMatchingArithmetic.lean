import Mathlib

namespace ResearchVerification

/-- The excess inactive equations after eliminating complementary coordinates. -/
theorem vectorCollision_complement_budget (b c m q t : ℤ) :
    (b - 1 - t) * m - q * (c - (t + 1) * m) =
      m * (t * (q - 1) - (m - 1)) -
        (q * (c - m) - (b - 1) * m - m * (m - 1)) := by
  ring

/-- Uniform critical threshold comparison in the middle-divisible branch. -/
theorem vectorCollision_threshold_difference (b m q t : ℤ) :
    (b * m - 1) * (q * (t + 2)) - ((t + 1) * m - 1) * (b * q + 1) =
      (m + 1) * b * q - (m + q) * (t + 1) - q + 1 := by
  ring

/-- The residual corank after a matched rectangular block has maximal rank. -/
theorem vectorCollision_matched_defect (w beta : ℤ) (hw : 0 ≤ w) :
    w - min w (max 0 (w - beta)) + max 0 (beta - w) = max 0 beta := by
  omega

end ResearchVerification
