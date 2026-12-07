import Mathlib

namespace ResearchVerification

/-- If the rank is bounded by twice its scalar projection dimension,
    the balanced residual cut inequalities reduce to the total cut. -/
theorem multiOwner_balancedCut (R M J : ℕ) (h : M ≤ 2 * J) :
    max (2 * R - M) (R - J) = 2 * R - M := by
  apply max_eq_left
  omega

/-- Radial evaluations consume the exact two-scalar dimension budget. -/
theorem multiOwner_radialBudget (h z K : ℤ) :
    2 * (h * h - K) - (2 * h * (h - z) - 2 * (K - z)) =
      2 * z * (h - 1) := by ring

#print axioms multiOwner_balancedCut
#print axioms multiOwner_radialBudget

end ResearchVerification
