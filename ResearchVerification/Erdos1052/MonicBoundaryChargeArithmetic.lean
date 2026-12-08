import Mathlib

namespace ResearchVerification.Erdos1052.MonicBoundaryChargeArithmetic

/-- Residue-field step in the local coprimality certificate. -/
theorem charged_row_nonzero {R : Type*} [Ring R] [Nontrivial R]
    (m c : R) (hm : m = 0) : m * c - 1 ≠ 0 := by
  simp [hm]

/-- Scalar rearrangement of the effective resultant bound only. -/
theorem residual_lower_bound (delta g d M R C : ℝ)
    (hd : 0 < d) (hM : 0 < M)
    (h : delta * g ≤ 2*d*M*R + delta*g/4 + C*M^2)
    (hC : C*M^2 ≤ delta*g/4) :
    delta*g/(4*d*M) ≤ R := by
  apply (div_le_iff₀ (by positivity : 0 < 4*d*M)).2
  nlinarith only [h, hC]

#print axioms charged_row_nonzero
#print axioms residual_lower_bound

end ResearchVerification.Erdos1052.MonicBoundaryChargeArithmetic
