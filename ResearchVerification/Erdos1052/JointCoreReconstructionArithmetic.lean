import Mathlib

namespace ResearchVerification.Erdos1052.JointCoreReconstructionArithmetic

/-- The lattice step in the joint uncoloured core argument. -/
theorem jointCore_integer_gap (A B J : ℤ)
    (h : |B * J - A| < 1) : B * J = A := by
  have hlo := (abs_lt.mp h).1
  have hhi := (abs_lt.mp h).2
  omega

/-- A loss multiplier and a source correction bound the relative error. -/
theorem jointCore_relative_error (q f : ℚ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hf : 1 ≤ f) :
    |q * f - 1| ≤ max (1 - q) (f - 1) := by
  have hlo : q ≤ q * f := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hq0
  have hhi : q * f ≤ f := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 (by linarith : 0 ≤ f)
  rw [abs_le]
  constructor
  · have hm : 1 - q ≤ max (1 - q) (f - 1) := le_max_left _ _
    linarith
  · have hm : f - 1 ≤ max (1 - q) (f - 1) := le_max_right _ _
    linarith

/-- Rational separation with the numerator-scaled loss. -/
theorem jointCore_fraction_gap (A B J : ℤ) (hA : 0 < A) (hB : 0 < B)
    (q f : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hf : 1 ≤ f)
    (hrel : (J : ℚ) = (A : ℚ) / (B : ℚ) * q * f)
    (heps : (A : ℚ) * max (1 - q) (f - 1) < 1) : B * J = A := by
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hB)
  have hAq : 0 < (A : ℚ) := by exact_mod_cast hA
  have hcross : (B : ℚ) * (J : ℚ) = (A : ℚ) * (q * f) := by
    rw [hrel]
    field_simp [hBq] <;> ring
  have heq : (A : ℚ) * (q * f) - (A : ℚ) = (A : ℚ) * (q * f - 1) := by ring
  have habs : |(B : ℚ) * (J : ℚ) - (A : ℚ)| < 1 := by
    rw [hcross, heq, abs_mul, abs_of_pos hAq]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (jointCore_relative_error q f hq0 hq1 hf) (le_of_lt hAq)) heps
  have hlo : (-1 : ℤ) < B * J - A := by exact_mod_cast (abs_lt.mp habs).1
  have hhi : B * J - A < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
  omega

#print axioms jointCore_integer_gap
#print axioms jointCore_relative_error
#print axioms jointCore_fraction_gap

end ResearchVerification.Erdos1052.JointCoreReconstructionArithmetic
