import Mathlib

namespace ResearchVerification.Friedland

theorem slopeQuotientIdentity (a m r h : ℤ) :
    (a*m-2*r)*(m-1) - (a*(m-h)-2*r)*(m-h-1) =
      h*(a*(2*m-h-1)-2*r) := by ring

theorem slopeCollinearIdentity (a m r j : ℤ) :
    a*(m-1)-r - ((a-j)*(m-1-j)-(r-j)) =
      j*(a+m-2-j) := by ring

theorem slopeOddHalfSupport (s m r : ℤ) (hs : 1 ≤ s) (hm : 2*s+1 ≤ m)
    (hr : 2*(2*s+1)*m - (2*s+1)*(2*s-1) ≤ 4*r) :
    ((2*s+1)-(s+1))*(m-1-(s+1)) ≤ r-(s+1) := by
  nlinarith

theorem slopeOddBudget (s r : ℤ) (hr : 3*r ≥ (2*s+1)^2) :
    s*(s+1) < r := by
  nlinarith [sq_nonneg (2*s+1)]

#print axioms slopeQuotientIdentity
#print axioms slopeCollinearIdentity
#print axioms slopeOddHalfSupport
#print axioms slopeOddBudget

end ResearchVerification.Friedland
