import Mathlib

namespace ResearchVerification.Erdos1052

/-- The normalized smaller signed half grows under an odd-multiple extension. -/
theorem divisibilityTransfer_minus_strict (x y : ℚ)
    (hx : x ≤ 1 / 2) (hy : 0 < y) (hyx : y < x) :
    1 - x + x ^ 2 / 2 < 1 - y + y ^ 2 / 2 := by
  have h₁ : 0 < x - y := sub_pos.mpr hyx
  have h₂ : 0 < 2 - x - y := by linarith
  have h := mul_pos h₁ h₂
  nlinarith

/-- The other signed quotient is strictly larger than one half. -/
theorem divisibilityTransfer_plus_half (x y : ℚ)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hy : y ≤ 1 / 8) :
    1 + x + x ^ 2 / 2 < 2 * (1 - y + y ^ 2 / 2) := by
  have h₁ : 0 ≤ (1 / 2 - x) * (1 / 2 + x) :=
    mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ y ^ 2 := sq_nonneg y
  nlinarith

/-- If one parity of layers always charges, any two consecutive layers include a charged one. -/
theorem divisibilityTransfer_parity_cover (charged : ℕ → Prop) (r j : ℕ)
    (h : ∀ i, i % 2 = r % 2 → charged i) : charged j ∨ charged (j + 1) := by
  by_cases hj : j % 2 = r % 2
  · exact Or.inl (h j hj)
  · exact Or.inr (h (j + 1) (by omega))

/-- A charge-free interval cannot contain two consecutive layers under the cover. -/
theorem divisibilityTransfer_single_layer (charged : ℕ → Prop) (j t : ℕ)
    (h : ∀ i, charged i ∨ charged (i + 1))
    (hfree : ∀ i, j ≤ i → i < j + t → ¬ charged i) : t ≤ 1 := by
  by_contra ht
  rcases h j with hj | hj
  · exact (hfree j (by omega) (by omega)) hj
  · exact (hfree (j + 1) (by omega) (by omega)) hj

/-- The disjoint new-packet budget expressed with natural-number differences. -/
theorem divisibilityTransfer_increment (X X' C C' : ℕ)
    (h : X + (C' - C) ≤ X') : C' - C ≤ X' - X := by omega

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.divisibilityTransfer_minus_strict
#print axioms ResearchVerification.Erdos1052.divisibilityTransfer_plus_half
#print axioms ResearchVerification.Erdos1052.divisibilityTransfer_parity_cover
#print axioms ResearchVerification.Erdos1052.divisibilityTransfer_single_layer
#print axioms ResearchVerification.Erdos1052.divisibilityTransfer_increment
