import Mathlib

namespace ResearchVerification.SharedTailArithmetic

theorem deficit_le {C T z : ℚ} (hT : 0 < T) (hz : 0 ≤ z)
    (h : T * (1 - z) ≤ C) : max 0 (1 - C / T) ≤ z := by
  apply max_le hz
  have hh : 1 - z ≤ C / T := (le_div_iff₀ hT).2 (by
    simpa [mul_comm] using h)
  linarith

theorem shared_two {C₁ C₂ T₁ T₂ z₁ z₂ z : ℚ}
    (ht₁ : 0 < T₁) (ht₂ : 0 < T₂)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (h₁ : T₁ * (1 - z₁) ≤ C₁) (h₂ : T₂ * (1 - z₂) ≤ C₂)
    (hs : z₁ + z₂ ≤ z) :
    max 0 (1 - C₁ / T₁) + max 0 (1 - C₂ / T₂) ≤ z := by
  exact le_trans (add_le_add (deficit_le ht₁ hz₁ h₁) (deficit_le ht₂ hz₂ h₂)) hs

end ResearchVerification.SharedTailArithmetic

#print axioms ResearchVerification.SharedTailArithmetic.deficit_le
#print axioms ResearchVerification.SharedTailArithmetic.shared_two
