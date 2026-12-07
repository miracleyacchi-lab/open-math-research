import Mathlib

namespace ResearchVerification.Erdos1052.HierarchicalDefectArithmetic

/-- Final arithmetic step of the hierarchical transfer bound. -/
theorem hierarchical_transfer_bound
    (g t s w d : ℕ) (hg : 0 < g) (hw : w ≤ s)
    (hs : s < 2 * t) (hd : g * t ≤ d) : g * w < 2 * d := by
  calc
    g * w < g * (2 * t) := mul_lt_mul_of_pos_left (lt_of_le_of_lt hw hs) hg
    _ = 2 * (g * t) := by ring
    _ ≤ 2 * d := Nat.mul_le_mul_left 2 hd

#print axioms hierarchical_transfer_bound

end ResearchVerification.Erdos1052.HierarchicalDefectArithmetic
