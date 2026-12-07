import Mathlib

namespace ResearchVerification.Erdos1052.BivariateCurvatureArithmetic

/-- The two-by-two Cayley-Hamilton identity in quadratic-form coordinates. -/
theorem trace_det_quadratic (a b c x y : ℝ) :
    (a + c) * (a * x^2 + 2 * b * x * y + c * y^2) -
      (a * c - b^2) * (x^2 + y^2) =
      (a * x + b * y)^2 + (b * x + c * y)^2 := by
  ring

/-- Arithmetic consequence for a weighted pure/charged pair. -/
theorem pair_trace_bound (A B h w x y : ℝ) :
    A * B * w^2 * (x^2 + y^2) ≤
      (A + B * (h^2 + w^2)) * (A * x^2 + B * (h * x + w * y)^2) := by
  have he :
      (A + B * (h^2 + w^2)) * (A * x^2 + B * (h * x + w * y)^2) -
      A * B * w^2 * (x^2 + y^2) =
      ((A + B * h^2) * x + B * h * w * y)^2 +
      (B * h * w * x + B * w^2 * y)^2 := by ring
  have hn : 0 ≤ ((A + B * h^2) * x + B * h * w * y)^2 +
      (B * h * w * x + B * w^2 * y)^2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← he] at hn
  exact sub_nonneg.mp hn

/-- Rational constants used in the weighted child contraction. -/
theorem child_contraction_constants :
    (4 : ℚ) / 7 < 16 / 25 ∧
    (12 / 11 : ℚ)^2 * (4 / 7) < 25 / 36 := by
  norm_num

/-- Rational checks only, not a formalization of the prime forest theorem. -/
theorem uniform_curvature_constants :
    (81 : ℕ) * 2766 < 25 * 9000 ∧
    81 * 177510 < 25 * 600000 := by
  norm_num

#print axioms trace_det_quadratic
#print axioms pair_trace_bound
#print axioms child_contraction_constants
#print axioms uniform_curvature_constants

end ResearchVerification.Erdos1052.BivariateCurvatureArithmetic
