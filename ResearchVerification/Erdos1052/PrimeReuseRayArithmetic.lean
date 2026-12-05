import Mathlib

namespace ResearchVerification.Erdos1052.PrimeReuseRayArithmetic

/-- Bounded residual states force a bounded positive multiplier. -/
theorem bounded_state_multiplier (m z z' v : ℤ)
    (hz : 1 ≤ z) (hm : 0 ≤ m) (hz' : z' ≤ v)
    (hstep : z' = m * z - v) : m ≤ 2 * v := by
  have h : 0 ≤ m * (z - 1) := mul_nonneg hm (sub_nonneg.mpr hz)
  nlinarith only [h, hz', hstep]

/-- Integer first-exit inequality, after clearing denominators. -/
theorem positive_exit_bound (v z m m0 : ℤ)
    (hv : 0 ≤ v) (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hz : 1 ≤ m0 * z - 2 * v) :
    m ≤ m0 * (m * z - 2 * v) := by
  have hm' : 0 ≤ m := le_trans (le_of_lt hm0) hm
  have h1 : 0 ≤ m * (m0 * z - 2 * v - 1) :=
    mul_nonneg hm' (sub_nonneg.mpr hz)
  have h2 : 0 ≤ (m - m0) * v := mul_nonneg (sub_nonneg.mpr hm) hv
  nlinarith only [h1, h2]

#print axioms bounded_state_multiplier
#print axioms positive_exit_bound

end ResearchVerification.Erdos1052.PrimeReuseRayArithmetic
