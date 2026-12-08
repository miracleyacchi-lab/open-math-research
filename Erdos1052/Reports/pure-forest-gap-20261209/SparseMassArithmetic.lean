import Mathlib

namespace ResearchVerification.Erdos1052

-- Arithmetic helper only. The pure forest certificate and forest decomposition
-- are not formalized here. This draft has not been compiled.
theorem sparse_mass_scalar (x t : ℚ)
    (hx : x ≤ 1 / 2^39) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2^41) :
    (1 + x) * (2 - 1 / 2^35) < 2 * (1 - 10*t) * (1-t) := by
  have hmul := mul_le_mul_of_nonneg_right hx
    (by norm_num : 0 ≤ (2 : ℚ) - 1 / 2^35)
  have hsq : 0 ≤ t*t := mul_nonneg ht0 ht0
  norm_num at hmul ht ⊢
  nlinarith

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.sparse_mass_scalar
