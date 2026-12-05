import Mathlib

namespace ResearchVerification

/-- Signed base-five carry does not increase the sum of absolute coefficients. -/
theorem balancedDigitBudget_carry (q r : ℤ) (hr₁ : -2 ≤ r) (hr₂ : r ≤ 2) :
    |q| + |r| ≤ |5*q+r| := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have hx : 5*q+r ≤ 0 := by omega
    rw [abs_of_nonpos (le_of_lt hq), abs_of_nonpos hx]
    rcases le_total r 0 with hr | hr
    · rw [abs_of_nonpos hr]; omega
    · rw [abs_of_nonneg hr]; omega
  · subst q
    simp
  · have hx : 0 ≤ 5*q+r := by omega
    rw [abs_of_nonneg (le_of_lt hq), abs_of_nonneg hx]
    rcases le_total r 0 with hr | hr
    · rw [abs_of_nonpos hr]; omega
    · rw [abs_of_nonneg hr]; omega

/-- The squared rational safety check for the three-base constant. -/
theorem balancedDigitBudget_constant :
    (28 : ℕ)^2 * 30^12 * 3^9 < 25 * 2^82 := by
  norm_num

/-- A nonzero integer multiple of a positive integer has at least its magnitude. -/
theorem balancedDigitBudget_gap (L H D : ℤ) (hD : 0 < D)
    (hsmall : |L| < D) (h : L+D*H = 0) : L = 0 ∧ H = 0 := by
  have hb := abs_lt.mp hsmall
  have hH : H = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hle : H ≤ -1 := by omega
      have hm : D*H ≤ -D := by
        simpa using mul_le_mul_of_nonneg_left hle (le_of_lt hD)
      omega
    · have hge : 1 ≤ H := by omega
      have hm : D ≤ D*H := by
        simpa using mul_le_mul_of_nonneg_left hge (le_of_lt hD)
      omega
  exact ⟨by simpa [hH] using h, hH⟩

end ResearchVerification

#print axioms ResearchVerification.balancedDigitBudget_carry
#print axioms ResearchVerification.balancedDigitBudget_constant
#print axioms ResearchVerification.balancedDigitBudget_gap
