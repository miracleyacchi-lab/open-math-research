import Mathlib

namespace ResearchVerification

/-- Elementary arithmetic in the prime-pair path estimate; not the sieve theorem. -/
theorem mixedStartReciprocal (x : ℚ) (hx : 4 ≤ x) :
    1 / (x - 2) ≤ 2 / x := by
  have hp : 0 < x := by linarith
  have hq : 0 < x - 2 := by linarith
  apply (div_le_div_iff₀ hq hp).2
  linarith

end ResearchVerification

#print axioms ResearchVerification.mixedStartReciprocal
