import Mathlib

namespace ResearchVerification

/-- The second-order defect is strictly positive after exact cancellation of
    the linear part. The antichain coefficient inequality is proved on paper. -/
theorem antichain_quadratic_defect_pos (L S : ℤ)
    (hL : 0 < L) (hS : 2 * S ≤ L * L) : 0 < L * L - S := by
  have hSq : 0 < L * L := mul_pos hL hL
  linarith

/-- Exact expansion used before reduction modulo the second-order cutoff. -/
theorem antichain_quotient_linear_cancel (z L0 L1 S2 tail : ℤ)
    (hz : z = L0) :
    (1 + z) * (1 - L0 - L1 + S2 + tail) - 1 =
      -(L0 * L0 - S2) - L1 + ((1 + z) * tail - z * L1 + z * S2) := by
  subst z
  ring

/-- Rearrangement of the two positive-gap inequalities, over integers to
    avoid truncated subtraction. -/
theorem antichain_quotient_minimum_height (t r J : ℤ)
    (h : 3 * t - r * J ≤ 2 * t + (r + 1) * (2 * r * J + 1)) :
    t ≤ (2 * r * r + 3 * r) * J + r + 1 := by
  calc
    t ≤ r * J + (r + 1) * (2 * r * J + 1) := by linarith
    _ = (2 * r * r + 3 * r) * J + r + 1 := by ring

#print axioms antichain_quadratic_defect_pos
#print axioms antichain_quotient_linear_cancel
#print axioms antichain_quotient_minimum_height

end ResearchVerification
