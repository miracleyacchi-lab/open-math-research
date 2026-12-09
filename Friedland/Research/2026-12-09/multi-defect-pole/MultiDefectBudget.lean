import Mathlib

namespace ResearchVerification

-- Uncompiled draft: arithmetic identity only, not a geometric proof.
theorem multiDefectBudget (a b q r s d : ℤ)
    (h : 2*r + 2*q*(a+b-2) + d = 2*a*b) :
    2*(r+s*(b-q)) + 2*q*(a+s+b-2) + d = 2*(a+s)*b := by
  calc
    _ = (2*r + 2*q*(a+b-2) + d) + 2*s*b := by ring
    _ = _ := by rw [h]; ring

#print axioms multiDefectBudget

end ResearchVerification
