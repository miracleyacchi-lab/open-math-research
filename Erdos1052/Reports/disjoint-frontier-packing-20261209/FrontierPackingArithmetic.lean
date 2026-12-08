import Mathlib

namespace ResearchVerification.Erdos1052.FrontierPackingArithmetic

/-- The two-root partition maximum is bounded by independently charging both roots. -/
theorem pairPacking_le_independent (x y z : ℚ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    max (x * y) z ≤ max x z * max y z := by
  have hx' : 1 ≤ max x z := hx.trans (le_max_left _ _)
  have hy' : 1 ≤ max y z := hy.trans (le_max_left _ _)
  apply max_le
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (by linarith) (by linarith)
  · calc
      z ≤ max x z := le_max_right _ _
      _ = max x z * 1 := by ring
      _ ≤ max x z * max y z := mul_le_mul_of_nonneg_left hy' (by linarith)

end ResearchVerification.Erdos1052.FrontierPackingArithmetic

#print axioms ResearchVerification.Erdos1052.FrontierPackingArithmetic.pairPacking_le_independent
