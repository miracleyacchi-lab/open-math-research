import Mathlib

namespace ResearchVerification

/-- Arithmetic identity governing the 2-adic Ridout weight. -/
theorem nestedRayMonomial_height (u v w : ℕ) :
    u + v + w + (max u v - min u v) = 2 * max u v + w := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h]
    omega
  · rw [max_eq_left h, min_eq_right h]
    omega

/-- The smaller of two complementary charge sums is at most half their total. -/
theorem nestedRayMonomial_half (u v : ℕ) :
    2 * u ≤ u + v ∨ 2 * v ≤ u + v := by
  omega

/-- Strict integer separation used after clearing rational denominators. -/
theorem nestedRayMonomial_integer_gap (z : ℤ) (h₁ : -1 < z) (h₂ : z < 1) :
    z = 0 := by
  omega

end ResearchVerification

#print axioms ResearchVerification.nestedRayMonomial_height
#print axioms ResearchVerification.nestedRayMonomial_half
#print axioms ResearchVerification.nestedRayMonomial_integer_gap
