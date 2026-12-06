import Mathlib

namespace ResearchVerification

/-- The per-column deficit in a uniform all-label collision layout is exactly
    the original tangent dimension deficit divided by the column count. -/
theorem collisionTree_uniform_budget (b c m q : ℤ) :
    b * (q * (c - m) - (b - 1) * m - m * (m - 1)) =
      (m + q) * b * c - (b * m) * (m + q + b + c - 2) := by
  ring

/-- Ordered pairs split into the two directions across the children and
    the ordered pairs internal to each child. -/
theorem collisionTree_ordered_pairs (l h : ℤ) :
    (l + h) * (l + h - 1) =
      2 * l * h + l * (l - 1) + h * (h - 1) := by
  ring

/-- Auxiliary identity used to exclude c < 3*m in the sorted two-level range. -/
theorem collisionTree_threshold_identity (b m q : ℤ) :
    (b * m - 1) * (3 * q) - (3 * m - 1) * (b * q + 1) =
      b * q - 3 * q - 3 * m + 1 := by
  ring

end ResearchVerification
