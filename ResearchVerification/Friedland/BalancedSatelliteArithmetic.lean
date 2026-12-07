import Mathlib

namespace ResearchVerification

/-- Signed residual budget of a dimension-d anchor and q width-two satellites,
with independent unmarked row/column dimensions. -/
theorem balancedSatelliteSignedBudget (d q f g : ℤ) :
    d * (d + 2*q + f) * (d + 2*q + g) -
      d * (q+1) * (d + (d+2*q+f) + (d+2*q+g) - 2) =
      d * ((d-1+q)*(d-2+f+g)+f*g) := by
  ring

/-- Demoting s full points to first-only points increases the signed corank by sL. -/
theorem demotionSignedBudget (N d L t E s : ℤ) :
    N - (t-s)*(d+L) - d*(E+s) = N-t*(d+L)-d*E+s*L := by
  ring

/-- Upward completion of s marks, of which j replace external marks. -/
theorem promotionSignedBudget (N d L t E s j : ℤ) :
    N - (t+s)*(d+L) - d*(E-j) = N-t*(d+L)-d*E-(s*L+d*(s-j)) := by
  ring

#print axioms balancedSatelliteSignedBudget
#print axioms demotionSignedBudget
#print axioms promotionSignedBudget

end ResearchVerification
