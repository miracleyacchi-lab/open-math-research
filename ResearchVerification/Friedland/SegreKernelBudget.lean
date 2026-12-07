import Mathlib

namespace ResearchVerification.Friedland

/-- The first-width inequality makes the new linear-section cap automatic. -/
theorem segre_kernel_cap_of_first_width (d k R : ℤ)
    (hd : 4 ≤ d) (hk : 1 ≤ k) (h2 : 2 * k ≤ d)
    (hbudget : (d + 1) * (k + R) ≤ 2 * d * k) :
    R + 2 * k ≤ 2 * d - 3 := by
  have hlt : R < k := by
    by_contra! hn
    have hnon : 0 ≤ (d + 1) * (R - k) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  omega

/-- Transferring a nonnegative amount without crossing the original endpoints
cannot increase the sum of positive parts. -/
theorem positive_part_balance (a b δ : ℤ) (hδ : 0 ≤ δ)
    (h : δ ≤ a - b) :
    max 0 (a - δ) + max 0 (b + δ) ≤ max 0 a + max 0 b := by
  have ha : a ≤ max 0 a := le_max_right _ _
  have hb : b ≤ max 0 b := le_max_right _ _
  have ha0 : 0 ≤ max 0 a := le_max_left _ _
  have hb0 : 0 ≤ max 0 b := le_max_left _ _
  rcases le_total 0 (a - δ) with h1 | h1 <;>
    rcases le_total 0 (b + δ) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
    linarith
  · rw [max_eq_right h1, max_eq_left h2]
    linarith
  · rw [max_eq_left h1, max_eq_right h2]
    linarith
  · rw [max_eq_left h1, max_eq_left h2]
    linarith

end ResearchVerification.Friedland
