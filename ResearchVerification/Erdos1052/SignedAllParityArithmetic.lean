import Mathlib

namespace ResearchVerification.Erdos1052.SignedAllParityArithmetic

/-- The opposite five-source base closure gives the uniform half cap. -/
theorem half_lt_two (u f : ℚ) (hu : 0 ≤ u) (hf : 63 / 64 ≤ f)
    (ht : u * f < 313 / 160) : u < 2 := by
  have h := mul_le_mul_of_nonneg_left hf hu
  linarith

/-- The bridge at t=a+1 cannot fit the dyadic and five-adic budget. -/
theorem bridge_budget (x : ℚ) (hx : 8 ≤ x) :
    4 * x * (x + 1) < 5 * x ^ 2 := by
  have h : 0 < x * (x - 4) := by
    apply mul_pos <;> linarith
  nlinarith

/-- The normalized far-half error is strictly below the odd-integer grid. -/
theorem far_half_error (z : ℚ) (hz : 0 < z) (hsmall : z ≤ 1 / 8) :
    z / 2 + (13 / 8) * z ^ 2 < z := by
  have h : 0 < z * (4 - 13 * z) := by
    apply mul_pos <;> linarith
  nlinarith

#print axioms half_lt_two
#print axioms bridge_budget
#print axioms far_half_error

end ResearchVerification.Erdos1052.SignedAllParityArithmetic
