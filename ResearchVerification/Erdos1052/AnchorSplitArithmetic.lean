import Mathlib

namespace ResearchVerification.Erdos1052.AnchorSplitArithmetic

-- Elementary endpoint checks only; the forest theorem is not formalized.
theorem residue_seven (Y : ℕ) (h₄ : Y % 4 = 3) (h₃ : Y % 3 = 1) :
    Y % 12 = 7 := by omega

theorem transfer_upper (x t : ℚ) (hx : x ≤ 1499 / 1000)
    (ht : t ≤ x * (1 + 1 / (2 : ℚ)^64)) : t < 3 / 2 := by
  have h : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ)^64 := by positivity
  have hm := mul_le_mul_of_nonneg_right hx h
  have hc : (1499 / 1000 : ℚ) * (1 + 1 / (2 : ℚ)^64) < 3 / 2 := by norm_num
  exact lt_of_le_of_lt (le_trans ht hm) hc

theorem split_allocation (a b c d : Prop) (h₁ : a ∨ b) (h₂ : c ∨ d)
    (h₃ : ¬(a ∧ c)) (h₄ : ¬(b ∧ d)) : (a ∧ d) ∨ (b ∧ c) := by tauto

end ResearchVerification.Erdos1052.AnchorSplitArithmetic
#print axioms ResearchVerification.Erdos1052.AnchorSplitArithmetic.residue_seven
#print axioms ResearchVerification.Erdos1052.AnchorSplitArithmetic.transfer_upper
#print axioms ResearchVerification.Erdos1052.AnchorSplitArithmetic.split_allocation
