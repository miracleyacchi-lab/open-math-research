import Mathlib

namespace ResearchVerification.Erdos1052.SignedDigitRigidityArithmetic

/-- The elementary greedy comparison used in the binary minimum-weight proof. -/
theorem greedy_even_quotient (x y : ℕ) (h : x ≤ y + 1) :
    min x (1 + min x y) = x := by
  apply min_eq_left
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    omega
  · rw [min_eq_right hyx]
    omega

/-- Extension by two blocks of the exact alternating expansion. -/
theorem alternating_block_step (b D v t : ℤ) (k : ℕ)
    (hv : D * v = b + 1) (ht : D * t = b ^ k + 1) :
    D * (b ^ 2 * t + (1 - b) * v) = b ^ (k + 2) + 1 := by
  calc
    D * (b ^ 2 * t + (1 - b) * v) = b ^ 2 * (D * t) + (1 - b) * (D * v) := by ring
    _ = b ^ 2 * (b ^ k + 1) + (1 - b) * (b + 1) := by rw [ht, hv]
    _ = b ^ (k + 2) + 1 := by rw [pow_add]; ring

/-- The balanced-base-five carry cannot increase total signed digit weight. -/
theorem balanced_five_carry (q r : ℤ) (hr₁ : -2 ≤ r) (hr₂ : r ≤ 2) :
    |q| + |r| ≤ |5 * q + r| := by
  by_cases hq : q = 0
  · simp [hq]
  · by_cases hpos : 0 < q
    · rw [abs_of_nonneg (by omega : 0 ≤ q), abs_of_nonneg (by omega : 0 ≤ 5 * q + r)]
      by_cases hr : 0 ≤ r
      · rw [abs_of_nonneg hr]
        omega
      · rw [abs_of_nonpos (by omega : r ≤ 0)]
        omega
    · rw [abs_of_nonpos (by omega : q ≤ 0), abs_of_nonpos (by omega : 5 * q + r ≤ 0)]
      by_cases hr : 0 ≤ r
      · rw [abs_of_nonneg hr]
        omega
      · rw [abs_of_nonpos (by omega : r ≤ 0)]
        omega

end ResearchVerification.Erdos1052.SignedDigitRigidityArithmetic
