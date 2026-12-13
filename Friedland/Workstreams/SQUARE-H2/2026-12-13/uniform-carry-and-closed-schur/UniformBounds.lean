import Mathlib

/-! Exact scalar and structured lower-bound polynomials.
Standalone source candidate; no geometric hypotheses are proved here. -/
namespace ResearchVerification.Friedland.SquareH2.UniformBounds

theorem near_small (a : ℚ) (ha : 32 ≤ a) :
    0 ≤ (121/588)*a^2-(328/63)*a-34 ∧
    0 ≤ a^2/3-(106/9)*a+37 := by
  have h := sq_nonneg (a-32)
  constructor <;> nlinarith only [h,ha]

theorem near_large (a : ℚ) (ha : 32 ≤ a) :
    0 ≤ (77/300)*a^2-(2179/360)*a-34 ∧
    0 ≤ (5/12)*a^2-(5203/360)*a+37 := by
  have h := sq_nonneg (a-32)
  constructor <;> nlinarith only [h,ha]

theorem far (a : ℚ) (ha : 21 ≤ a) :
    0 ≤ (11/20)*a^2-(41/6)*a-15 ∧
    0 ≤ (4/5)*a^2-(107/6)*a+24 := by
  have h := sq_nonneg (a-21)
  constructor <;> nlinarith only [h,ha]

#print axioms near_small
#print axioms near_large
#print axioms far
end ResearchVerification.Friedland.SquareH2.UniformBounds
