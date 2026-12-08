import Mathlib

namespace ResearchVerification

/-- The ordinary-grid part of the point count is divisible by the denominator. -/
theorem reciprocalGridProduct (n p q u v : ℕ) :
    (p + n * u) * (q + n * v) =
      p * q + n * (u * q + v * p + n * u * v) := by
  ring

/-- Growing either long axis preserves the reciprocal-density hyperplane. -/
theorem reciprocalGridGrowth (n h a b c U V : ℕ)
    (hs : b + c = h * a + 2) :
    (b + n * h * U) + (c + n * h * V) = h * (a + n * (U + V)) + 2 := by
  calc
    (b + n * h * U) + (c + n * h * V) = (b + c) + h * (n * (U + V)) := by ring
    _ = h * (a + n * (U + V)) + 2 := by rw [hs]; ring

/-- For arbitrary numerator, growing by a batch preserves the rational slope. -/
theorem rationalGridGrowth (u n h a b c U V : ℕ)
    (hs : u * (b + c) = h * a + 2 * u) :
    u * ((b + n * h * U) + (c + n * h * V)) =
      h * (a + u * n * (U + V)) + 2 * u := by
  calc
    u * ((b + n * h * U) + (c + n * h * V)) =
        u * (b + c) + h * (u * n * (U + V)) := by ring
    _ = h * (a + u * n * (U + V)) + 2 * u := by rw [hs]; ring

end ResearchVerification
