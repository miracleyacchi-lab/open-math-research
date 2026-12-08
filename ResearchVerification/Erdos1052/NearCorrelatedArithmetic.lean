import Mathlib

namespace ResearchVerification.Erdos1052

/-- A positive two-factor excess forces a positive tangent excess. -/
theorem nearCorrelatedTwoFactor (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 1 < x * y) : 2 < x + y := by
  by_contra! hsum
  have hh := mul_nonneg (show 0 ≤ 2 - (x + y) by linarith)
    (show 0 ≤ 2 + (x + y) by linarith)
  nlinarith [sq_nonneg (x - y)]

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.nearCorrelatedTwoFactor
