import Mathlib

namespace ResearchVerification.Erdos1052

/-- Elementary strict greedy-ratio inequality; not the forest theorem. -/
theorem euler_greedy_factor_gap (x : ℚ) (hx : 0 < x) (hquarter : x ≤ 1 / 4) :
    (1 - x)^3 < 1 - 2*x := by
  have hp : 0 < 1 - 3*x + x^2 := by nlinarith [sq_nonneg x]
  have hpos := mul_pos hx hp
  calc
    (1 - x)^3 = (1 - 2*x) - x*(1 - 3*x + x^2) := by ring
    _ < 1 - 2*x := sub_lt_self _ hpos

/-- The scalar comparison used in the uniform reverse norm. -/
theorem euler_norm_scalar (z : ℚ) : 2*z*(1-z) ≤ 1/2 := by
  nlinarith [sq_nonneg (z - 1/2)]

/-- The explicit margin in the scaled evaluation estimate. -/
theorem euler_scaled_margin : (1/2 : ℚ) - 729/4096 > 1/4 := by
  norm_num

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.euler_greedy_factor_gap
#print axioms ResearchVerification.Erdos1052.euler_norm_scalar
#print axioms ResearchVerification.Erdos1052.euler_scaled_margin
