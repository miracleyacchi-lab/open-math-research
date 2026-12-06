import Mathlib

namespace ResearchVerification.Friedland

/-- Supply minus demand of the pure rectangular row-jet network. -/
theorem uniformRatioFlowBudget (m k v d : ℤ) :
    (m + k) * (v - 1) - (m + k + v - 2 + d) -
      ((m - 1) * (m + k + v - 2 + d) - (m + k) * (m + k - 1)) =
    k * (m + k + v - 2) - m * d := by
  ring

/-- Lower bound at a middle cut, after using at least two target labels. -/
theorem uniformRatioMiddleCut (l b j : ℤ) (hl : b + 1 ≤ l)
    (hb : 1 ≤ b) (hj : 1 ≤ j) :
    0 ≤ (j - 1) * l - (b - 1) * (j + 2) + 2 * (2 * b - j - 1) := by
  have h1 : 0 ≤ j - 1 := by omega
  have h2 : 0 ≤ l - b - 1 := by omega
  have h3 : 0 ≤ b - 1 := by omega
  rw [show (j - 1) * l - (b - 1) * (j + 2) + 2 * (2 * b - j - 1) =
    (j - 1) * (l - b - 1) + (b - 1) by ring]
  exact add_nonneg (mul_nonneg h1 h2) h3

/-- Exact total capacity precludes positive slack in either component. -/
theorem uniformRatioTwoComponentSaturation (a b c e s d : ℤ)
    (h1 : a * d ≤ b * s) (h2 : c * d ≤ e * s)
    (ht : (a + c) * d = (b + e) * s) :
    a * d = b * s ∧ c * d = e * s := by
  rw [add_mul, add_mul] at ht
  constructor <;> omega

end ResearchVerification.Friedland
