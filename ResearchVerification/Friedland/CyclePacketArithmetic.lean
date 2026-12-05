import Mathlib

namespace ResearchVerification.Friedland.CyclePacketArithmetic

/-- Common-root factorization preserves the two-dimensional rank budget. -/
theorem pairRankBudget (w n e : ℤ) :
    2 * e + min (2 * (w - e)) (2 * (n - e)) = min (2 * w) (2 * n) := by
  by_cases h : w ≤ n
  · rw [min_eq_left (by omega : 2 * (w - e) ≤ 2 * (n - e)),
      min_eq_left (by omega : 2 * w ≤ 2 * n)]
    ring
  · rw [min_eq_right (by omega : 2 * (n - e) ≤ 2 * (w - e)),
      min_eq_right (by omega : 2 * n ≤ 2 * w)]
    ring

/-- The scalar budget left after complete core, wing and cyclic packets. -/
theorem residualPacketBudget (w C J k f₁ f₂ d₁ d₂ : ℤ)
    (h₁ : k * (w - 1) = w * f₁ + d₁)
    (h₂ : k * (w - 2) = w * f₂ + d₂) :
    w * C + J * (k * (w - 1)) + (k - 1) * (k * (w - 2)) -
      w * (C + J * f₁ + (k - 1) * f₂) = J * d₁ + (k - 1) * d₂ := by
  rw [h₁, h₂]
  ring

/-- In the four-mark half-turn, the two pairs of quadratic factors coincide. -/
theorem halfTurnMixture (u₀ u₁ u₂ u₃ a₀ a₁ a₂ a₃ : ℂ) :
    Polynomial.C a₀ * ((Polynomial.X - Polynomial.C u₀) *
      (Polynomial.X - Polynomial.C u₂)) +
    Polynomial.C a₁ * ((Polynomial.X - Polynomial.C u₁) *
      (Polynomial.X - Polynomial.C u₃)) +
    Polynomial.C a₂ * ((Polynomial.X - Polynomial.C u₂) *
      (Polynomial.X - Polynomial.C u₀)) +
    Polynomial.C a₃ * ((Polynomial.X - Polynomial.C u₃) *
      (Polynomial.X - Polynomial.C u₁)) =
    (Polynomial.C a₀ + Polynomial.C a₂) * ((Polynomial.X - Polynomial.C u₀) *
      (Polynomial.X - Polynomial.C u₂)) +
    (Polynomial.C a₁ + Polynomial.C a₃) * ((Polynomial.X - Polynomial.C u₁) *
      (Polynomial.X - Polynomial.C u₃)) := by
  ring

end ResearchVerification.Friedland.CyclePacketArithmetic
