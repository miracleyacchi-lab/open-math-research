import Mathlib

namespace ResearchVerification.Erdos1052.SparseCouplingArithmetic

-- Report-only candidates; no compilation/axiom audit yet.
def Z (t : ℚ) : ℚ := (5 / 6) * t + 2 * (1 + t) * t / (1 - t)

theorem two_parameter_threshold :
    (1 + (1 : ℚ) / 2^38) * (2 - 1 / 2^35) <
      2 * (1 - Z (1 / 2^38)) * (1 - 1 / 2^42) := by
  norm_num [Z]

theorem sparse_threshold :
    let T : ℚ := 13 / (50 * 2^36)
    (1 + T) * (2 - 1 / 2^35) < 2 * (1 - Z T) * (1 - T^2) := by
  norm_num [Z]

theorem squarefree_threshold :
    (1 + (1 : ℚ) / 2^36) * (2 - 1 / 2^35) < 2 := by
  norm_num

#print axioms two_parameter_threshold
#print axioms sparse_threshold
#print axioms squarefree_threshold

end ResearchVerification.Erdos1052.SparseCouplingArithmetic
