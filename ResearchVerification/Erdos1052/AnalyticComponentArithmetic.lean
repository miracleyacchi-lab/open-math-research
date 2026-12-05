import Mathlib

namespace ResearchVerification

/-- The elementary bound used in the singleton-component flatness proof. -/
theorem analyticComponent_flat_factor (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (n : ℕ) : 1 - r ^ n ≤ (n : ℝ) * (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      1 - r ^ n * r = (1 - r) + r * (1 - r ^ n) := by ring
      _ ≤ (1 - r) + r * ((n : ℝ) * (1 - r)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih h0) _
      _ ≤ (1 - r) + 1 * ((n : ℝ) * (1 - r)) :=
        add_le_add_left
          (mul_le_mul_of_nonneg_right h1
            (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h1))) _
      _ = ((n : ℝ) + 1) * (1 - r) := by ring

#print axioms analyticComponent_flat_factor

end ResearchVerification
