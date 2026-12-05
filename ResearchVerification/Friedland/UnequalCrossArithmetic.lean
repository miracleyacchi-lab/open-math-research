import Mathlib

namespace ResearchVerification.Friedland

/-- Two distinct coefficient lines can be eliminated by one two-component evaluation. -/
theorem unequalCross_two_line_kernel {K : Type*} [Field K]
    (a b c d x y : K) (hdet : a * d - b * c ≠ 0)
    (h₁ : a * x + b * y = 0) (h₂ : c * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) * x = 0 := by
    linear_combination d * h₁ - b * h₂
  have hy : (a * d - b * c) * y = 0 := by
    linear_combination a * h₂ - c * h₁
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

/-- Convert the dimension of the two-source kernel to the rank budget. -/
theorem unequalCross_rank_budget (f g p q z : ℤ) :
    f + g - max 0 (max (f + g - (p + q + z)) (max (f - p - z) (g - q - z))) =
      min (f + g) (min (p + q + z) (min (g + p + z) (f + q + z))) := by
  omega

def unequalCrossPrimary (a b r m : ℤ) : ℤ :=
  (a - m) * (b - m) - (r - m)

/-- Half-small and half-large groups have the exact aggregate pair budget. -/
theorem unequalCross_half_group_identity (a b c r m : ℤ)
    (hr : 2 * r = (2 * m + 1) * c) :
    c * (unequalCrossPrimary a b r m + unequalCrossPrimary a b r (m + 1)) +
        2 * (r * (a + b + c - 2) - a * b * c) = 2 * c * m * m := by
  unfold unequalCrossPrimary
  linear_combination (a + b - 2) * hr

/-- A perfect two-parameter family, written with the even width `2*v`. -/
theorem unequalCross_family_perfect (m v : ℤ) :
    ((2 * m + 1) * (3 * v - 2 * m)) *
        ((4 * m + 2) + 2 * v + (6 * v - 4 * m) - 2) =
      (4 * m + 2) * (2 * v) * (6 * v - 4 * m) := by
  ring

theorem unequalCross_family_primary (m v : ℤ) :
    unequalCrossPrimary (4 * m + 2) (2 * v) ((2 * m + 1) * (3 * v - 2 * m)) m =
        m * m + m + v ∧
      unequalCrossPrimary (4 * m + 2) (2 * v) ((2 * m + 1) * (3 * v - 2 * m)) (m + 1) =
        m * m - m - v := by
  constructor
  · unfold unequalCrossPrimary
    ring
  · unfold unequalCrossPrimary
    ring

end ResearchVerification.Friedland
