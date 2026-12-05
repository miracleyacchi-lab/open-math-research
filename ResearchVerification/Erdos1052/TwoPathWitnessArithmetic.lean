import Mathlib

namespace ResearchVerification

/-- Exact residual transition for a multiplicative prime path. -/
theorem twoPathResidualStep (U C p A m : ℤ) :
    U * (m * p - 1) - C * (m * A) =
      m * (U * p - C * A) - U := by
  ring

/-- Cross-product identity giving the monotonicity of the exit-gap bound. -/
theorem twoPathExitIdentity (U z p m m0 : ℤ) :
    (m * z - 2 * U) * (m0 * p - 2) -
      (m0 * z - 2 * U) * (m * p - 2) =
      2 * (m - m0) * (U * p - z) := by
  ring

/-- Two quarter-gap errors cannot bridge a positive full gap. -/
theorem twoPathQuarterGap (d x y z : ℝ)
    (hd : 0 < d) (hgap : d ≤ x)
    (htriangle : x ≤ y + z)
    (hy : y ≤ d / 4) (hz : z ≤ d / 4) : False := by
  linarith only [hd, hgap, htriangle, hy, hz]

end ResearchVerification

#print axioms ResearchVerification.twoPathResidualStep
#print axioms ResearchVerification.twoPathExitIdentity
#print axioms ResearchVerification.twoPathQuarterGap
