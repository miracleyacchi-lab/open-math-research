import Mathlib

namespace ResearchVerification.Erdos1052.GlobalAnchorVisibilityArithmetic

-- Arithmetic endpoints only. The packing and visibility proof is not formalized.
theorem not_integer_in_open_unit (z : ℚ) (m k : ℤ)
    (hz : z = (k : ℚ)) (hl : (m : ℚ) < z)
    (hu : z < (m : ℚ) + 1) : False := by
  by_cases h : k ≤ m
  · have hc : (k : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
    linarith
  · have hi : m + 1 ≤ k := by omega
    have hc : ((m + 1 : ℤ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hi
    push_cast at hc
    linarith

theorem three_free_anchor_lower :
    (87 / 103 : ℚ) + 18 / 73 > 1 ∧
    (87 / 103 : ℚ) + 16 / 61 > 1 := by norm_num

theorem anchor_interval_constants :
    (2 / 3 : ℚ) + 87 / 103 > 1 ∧
    (2 / 3 : ℚ) + 87 / 103 + 18 / 73 + 16 / 61 > 2 ∧
    (2 / 3 : ℚ) + 1282 / 1000 + 50 / 65536 < 2 ∧
    (2 / 3 : ℚ) + 1536 / 1000 + 50 / 65536 < 3 ∧
    (2 / 3 : ℚ) + 18 / 73 + 16 / 61 > 1 ∧
    (2 / 3 : ℚ) + 677 / 1000 + 50 / 65536 < 2 ∧
    (2 / 3 : ℚ) + 141 / 1000 + 50 / 65536 < 1 := by norm_num

end ResearchVerification.Erdos1052.GlobalAnchorVisibilityArithmetic
#print axioms ResearchVerification.Erdos1052.GlobalAnchorVisibilityArithmetic.not_integer_in_open_unit
#print axioms ResearchVerification.Erdos1052.GlobalAnchorVisibilityArithmetic.three_free_anchor_lower
#print axioms ResearchVerification.Erdos1052.GlobalAnchorVisibilityArithmetic.anchor_interval_constants
