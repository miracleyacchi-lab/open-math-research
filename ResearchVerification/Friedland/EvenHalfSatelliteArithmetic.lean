import Mathlib

namespace ResearchVerification

/-- Signed full tangent residual for a variable anchor with width-two satellites. -/
theorem evenHalfSatelliteSignedBudget (d v q f g : ℤ) :
    d*(v+2*q+f)*(v+2*q+g) - (v+d*q)*(d+(v+2*q+f)+(v+2*q+g)-2) =
      (d-2)*v*(v-1)+(d-2)*q*(2*v-d)+(f+g)*((d-1)*v+d*q)+d*f*g := by
  ring

/-- With d=2h and v=h*l, the anchor residual is divisible by d. -/
theorem evenHalfAnchorBudget (h l : ℤ) :
    (2*h-2)*(h*l)*(h*l-1) = (2*h)*((h-1)*l*(h*l-1)) := by
  ring

/-- Two odd half-anchor external strips pool without a rounding loss. -/
theorem evenHalfStripPairBudget (h k : ℤ) :
    2*(h*(2*k+1))*(2*h-1) =
      (2*h)*(2*(h*(2*k+1)-k-1)+1) := by
  ring

#print axioms evenHalfSatelliteSignedBudget
#print axioms evenHalfAnchorBudget
#print axioms evenHalfStripPairBudget

/-- Exact signed budget under proportional group scaling. -/
theorem proportionalPartialBudget (p s b c n E : ℤ) :
    (p*s)*b*c-(s*n)*(p*s+b+c-2)-(p*s)*E =
      s*(p*b*c-n*(p+b+c-2)-p*(E+(s-1)*n)) := by
  ring

/-- Balanced pair allocation: n or n+1 marks in s pairs. -/
theorem balancedPairRemainderBudget (s b c n k E : ℤ) :
    (2*s)*b*c-(s*n+k)*(2*s+b+c-2)-(2*s)*E =
      s*(2*(b*c-(s*n+k)-E)-n*(b+c-2))-k*(b+c-2) := by
  ring

#print axioms proportionalPartialBudget
#print axioms balancedPairRemainderBudget

end ResearchVerification
