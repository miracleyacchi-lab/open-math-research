import Mathlib

namespace ResearchVerification

/-- Opposite sides of a real slope force a positive integral determinant. -/
theorem coupledTransferPairDeterminant (alpha : ℝ) (x y z h : ℤ)
    (hx : 0 < x) (hz : 0 < z)
    (hb : (y : ℝ) < alpha * (x : ℝ))
    (hf : alpha * (z : ℝ) < (h : ℝ)) :
    1 ≤ x * h - z * y := by
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hz' : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hp : 0 < (x : ℝ) * ((h : ℝ) - alpha * (z : ℝ)) :=
    mul_pos hx' (sub_pos.mpr hf)
  have hq : 0 < (z : ℝ) * (alpha * (x : ℝ) - (y : ℝ)) :=
    mul_pos hz' (sub_pos.mpr hb)
  have he : (x : ℝ) * ((h : ℝ) - alpha * (z : ℝ)) +
      (z : ℝ) * (alpha * (x : ℝ) - (y : ℝ)) =
      (x : ℝ) * (h : ℝ) - (z : ℝ) * (y : ℝ) := by ring
  have hr : 0 < (x : ℝ) * (h : ℝ) - (z : ℝ) * (y : ℝ) := by
    rw [← he]
    exact add_pos hp hq
  have hi : 0 < x * h - z * y := by exact_mod_cast hr
  omega

/-- The determinant of the complete two-source transfer vectors. -/
theorem coupledTransferTotalDeterminant (X Y : ℤ) :
    X * (Y + 1) - X * Y = X := by
  ring

/-- An upper bound on the contribution from selected positive-slope pairs. -/
theorem coupledTransferPositiveBudget (X x z eps eta : ℝ)
    (hx : x ≤ X) (hz : z ≤ X) (he : 0 ≤ eps) (hf : 0 ≤ eta) :
    x * eta + z * eps ≤ X * (eps + eta) := by
  calc
    x * eta + z * eps ≤ X * eta + X * eps :=
      add_le_add (mul_le_mul_of_nonneg_right hx hf)
        (mul_le_mul_of_nonneg_right hz he)
    _ = X * (eps + eta) := by ring

/-- Bilinearity of the double determinant sum over finite index sets. -/
theorem coupledTransferFiniteSum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (x y : ι → ℤ) (z h : κ → ℤ) :
    (∑ i ∈ s, ∑ j ∈ t, (x i * h j - y i * z j)) =
      (∑ i ∈ s, x i) * (∑ j ∈ t, h j) -
        (∑ i ∈ s, y i) * (∑ j ∈ t, z j) := by
  calc
    (∑ i ∈ s, ∑ j ∈ t, (x i * h j - y i * z j)) =
        ∑ i ∈ s, (x i * (∑ j ∈ t, h j) - y i * (∑ j ∈ t, z j)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_mul]

end ResearchVerification

#print axioms ResearchVerification.coupledTransferPairDeterminant
#print axioms ResearchVerification.coupledTransferTotalDeterminant
#print axioms ResearchVerification.coupledTransferPositiveBudget
#print axioms ResearchVerification.coupledTransferFiniteSum
