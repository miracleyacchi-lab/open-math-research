import Mathlib

/- Arithmetic candidates only. Not compiled in the current environment. -/
namespace Erdos1052TripleQuotient

theorem triple_identity (x : ℤ) :
    (x + 1) * (x ^ 2 - x + 1) = x ^ 3 + 1 := by
  ring

theorem quotient_near_power (x : ℤ) (hx : 2 ≤ x) :
    x ^ 2 - x + 1 < x ^ 2 ∧ x ^ 2 < 2 * (x ^ 2 - x + 1) := by
  constructor
  · linarith
  · nlinarith [sq_nonneg (x - 1)]

theorem triple_ratio_gap (x : ℤ) (hx : 4 ≤ x) :
    3 * x ^ 2 < 4 * (x ^ 2 - x + 1) := by
  nlinarith [sq_nonneg (x - 4)]

theorem unary_step (x t : ℤ) :
    2 * (1 + t * (x - 1)) - 1 = 1 + (2 * t) * (x - 1) := by
  ring

end Erdos1052TripleQuotient
