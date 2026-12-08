import Mathlib

namespace ResearchVerification.Friedland

/-- The numerator of the uniform half-tangent budget lower bound. -/
theorem halfTangent_tail_positive (m : ℝ) (hm : 40 ≤ m) :
    0 < 7 * m^2 - 240 * m - 224 := by
  nlinarith [sq_nonneg (m - 40)]

/-- The quadratic identity used in the balanced split. -/
theorem halfTangent_budget_identity (a m : ℝ) :
    (a + m - 2)^2 - a * (a + 2*m - 2) = (m - 2)^2 - 2*a := by
  ring

end ResearchVerification.Friedland

#print axioms ResearchVerification.Friedland.halfTangent_tail_positive
#print axioms ResearchVerification.Friedland.halfTangent_budget_identity
