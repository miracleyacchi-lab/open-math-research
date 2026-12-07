import Mathlib

namespace ResearchVerification

/-- The cross-multiplied tail estimate after a nondoubling step in a 3-free tree. -/
theorem visibility_tail_cross_mul (h m q : ℚ)
    (hm : 8 ≤ m) (hq : 3 ≤ q) (hh : 2 * (h + 1) ≤ m) :
    2 * (h + 1) * (8 * q - 2) ≤ 8 * (m * q - 2) := by
  calc
    2 * (h + 1) * (8 * q - 2) ≤ m * (8 * q - 2) :=
      mul_le_mul_of_nonneg_right hh (by linarith)
    _ ≤ 8 * (m * q - 2) := by nlinarith

/-- Cleared recurrence at an invisible derivative pole. -/
theorem visibility_child_residual (p H k C : ℚ)
    (heq : p * k = (p + 1) * C + H) :
    (p + 1) * (k - C) = H + k := by
  nlinarith

/-- The two signed source factors and their product. -/
theorem visibility_signed_product (x y : ℤ) (hy : y ^ 2 = 2 * x) :
    (x - y + 1) * (x + y + 1) = x ^ 2 + 1 := by
  nlinarith

/-- The threshold inequality used to force an invisible primitive root. -/
theorem visibility_threshold (x C : ℝ) (hc : C ≤ x) :
    ¬ x ^ 3 + 1 ≤ C * x ^ 2 := by
  have hmul : C * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg x)
  intro h
  nlinarith

#print axioms visibility_tail_cross_mul
#print axioms visibility_child_residual
#print axioms visibility_signed_product
#print axioms visibility_threshold

end ResearchVerification
