import Mathlib

namespace ResearchVerification

/-- Arithmetic step only; not the hyperelliptic height theorem. -/
theorem effectiveSignedCurveSquare (y eps : ℚ) :
    2 * (1 + eps * y + y^2 / 2) - 1 = (y + eps)^2 + 1 - eps^2 := by
  ring

theorem effectiveSignedCurveConicProduct (x b z d : ℚ)
    (h : (x-b)^2-z^2=d^2) :
    (x-b+z)*(x-b-z)=d^2 := by
  calc
    (x-b+z)*(x-b-z) = (x-b)^2-z^2 := by ring
    _ = d^2 := h

theorem effectiveSignedCurveConicSum (x b z : ℚ) :
    (x-b+z)+(x-b-z)=2*(x-b) := by ring

#print axioms effectiveSignedCurveSquare
#print axioms effectiveSignedCurveConicProduct
#print axioms effectiveSignedCurveConicSum

end ResearchVerification
