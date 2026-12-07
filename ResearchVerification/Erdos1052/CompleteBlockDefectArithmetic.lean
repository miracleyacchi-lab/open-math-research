import Mathlib

namespace ResearchVerification.CompleteBlockDefect

-- Arithmetic helpers only, not the source forest theorem or H2.
theorem two_block_expansion (s t d f : ℚ) :
    (s + d) * (t + f) - s * t = s * f + t * d + d * f := by
  ring

theorem matched_defect_factor (c d f s a : ℚ)
    (hc : c * d * f = 1) (hm : c * f * s = a) : s = d * a := by
  calc
    s = (c * d * f) * s := by rw [hc, one_mul]
    _ = d * (c * f * s) := by ring
    _ = d * a := by rw [hm]

theorem weighted_budget_identity (a b g : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0) :
    (a * b / g)^2 * (g^2 / (a * b)) = a * b := by
  field_simp <;> ring

end ResearchVerification.CompleteBlockDefect

#print axioms ResearchVerification.CompleteBlockDefect.two_block_expansion
#print axioms ResearchVerification.CompleteBlockDefect.matched_defect_factor
#print axioms ResearchVerification.CompleteBlockDefect.weighted_budget_identity
