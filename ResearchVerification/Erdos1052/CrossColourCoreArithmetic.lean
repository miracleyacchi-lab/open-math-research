import Mathlib

namespace ResearchVerification

-- Arithmetic helpers only; not the analytic or forest theorem.
theorem crossColour_tail_step (b : ℚ) (hb : 32 ≤ b) :
    2 * (b + 3)^2 + 5 ≤ 2 * (2 * (b + 1)^2 + 5) := by
  nlinarith [sq_nonneg (b - 32)]

theorem crossColour_mod_three_zero (A B : ℕ)
    (hA : A % 3 ≠ 0) (hB : B % 3 = 1) (h : A + 1 = B) : False := by
  omega

theorem crossColour_mod_three_two (A B : ℕ)
    (hA : A % 3 ≠ 0) (hB : B % 3 = 1) (h : A = B + 23) : False := by
  omega

end ResearchVerification
