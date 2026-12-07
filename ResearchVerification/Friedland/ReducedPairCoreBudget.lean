import Mathlib

namespace ResearchVerification

/-- Signed budget for the exact restricted pair conormal formula. -/
theorem reducedPairRectBudget (s b c t : ℤ) :
    2 * (b-t) * (c-t) - t * ((s-1-(b-t)) + (s-1-(c-t))) =
      2*b*c - t*(b+c+2*s-2) := by
  ring

/-- The remaining mixed arm budget at arbitrary even square width. -/
theorem reducedPairMixedBudget (s m t h : ℤ) :
    2*s*(m*m-t*(m+s-1)-h) =
      2*s*m*m-(s*t+h)*(2*s+2*m-2)+2*h*(m-1) := by
  ring

/-- The dimension count bounds the signed residual, not the rank of its map. -/
theorem reducedPairMixedCapacity (s m t h : ℤ)
    (hb : s*m*m ≤ (s*t+h)*(m+s-1)) :
    s*(m*m-t*(m+s-1)-h) ≤ h*(m-1) := by
  calc
    s*(m*m-t*(m+s-1)-h) =
        s*m*m-(s*t+h)*(m+s-1)+h*(m-1) := by ring
    _ ≤ h*(m-1) := by linarith

end ResearchVerification

#print axioms ResearchVerification.reducedPairRectBudget
#print axioms ResearchVerification.reducedPairMixedBudget
#print axioms ResearchVerification.reducedPairMixedCapacity
