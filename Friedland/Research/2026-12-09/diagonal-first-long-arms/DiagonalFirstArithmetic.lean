import Mathlib

namespace ResearchVerification

/-- Arithmetic budget for the balanced diagonal-first reduction.
This does not certify the geometric residual map. -/
theorem balancedDiagonalFirstBudget (a m q r : ℤ)
    (ha : 0 ≤ a) (hm : 9 ≤ m) (hq : 2 * q ≤ m + 1)
    (hbudget : a * m ≤ 3 * r) : a * (q + 1) ≤ 2 * r := by
  have h : 3 * (q + 1) ≤ 2 * m := by omega
  have hmul := mul_le_mul_of_nonneg_left h ha
  nlinarith

end ResearchVerification
