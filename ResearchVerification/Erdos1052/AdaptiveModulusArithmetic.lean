import Mathlib

namespace ResearchVerification

/-- Arithmetic identity behind generation by odd residues. -/
theorem adaptiveModulus_neg_one_identity (x : ℤ) :
    (x - 2)^2 + (x - 4) = x * (x - 3) := by
  ring

/-- Elementary lower count in the complete-cycle portion of an offset list. -/
theorem adaptiveModulus_cycle_count (d q r L : ℕ)
    (hq : 1 ≤ q) (hr : r < d) (hL : L = d*q+r) :
    L+1 ≤ 4*(d*q) := by
  have h : d ≤ d*q := by
    simpa using Nat.mul_le_mul_left d hq
  omega

end ResearchVerification

#print axioms ResearchVerification.adaptiveModulus_neg_one_identity
#print axioms ResearchVerification.adaptiveModulus_cycle_count
