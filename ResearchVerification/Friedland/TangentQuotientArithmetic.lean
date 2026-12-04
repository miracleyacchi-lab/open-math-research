import Mathlib

namespace ResearchVerification.Friedland.TangentQuotientArithmetic

/-- Arithmetic in the all-arm quotient bound. Geometry is not formalized here. -/
theorem local_budget_difference (m d s Q h : ℤ) :
    m*d*(s-1)+h*(d-1)-(m*(d*s-Q)+Q-1) =
      (m-1)*(Q-d)+(h-1)*(d-1) := by
  ring

/-- Difference quotient for the shared rank-one evaluation, without division. -/
theorem bilinear_expansion {R : Type*} [CommRing R] (y z v w t : R) :
    (y+t*v)*(z+t*w)-y*z = t*(v*z+y*w)+t^2*v*w := by
  ring

/-- Integer parameter k is half of the group size d. -/
theorem family_budget (k : ℤ) :
    let d := 2*k
    let Q := 3*k-1
    let a := d*Q
    let b := 2*d
    let c := a+2*d+1
    let r := a*d+Q
    r*(a+b+c-2)-a*b*c = 12*k^2-7*k+1 ∧
    a+b+c-2-(r*(a+b+c-2)-a*b*c) = 11*k-2 := by
  dsimp
  constructor <;> ring

/-- Gain over the previous common-factor group bound, and new sufficient margin. -/
theorem family_margins (k : ℤ) :
    let a := 2*k*(3*k-1)
    let c := a+4*k+1
    let e := 3*k+1
    let Q := 3*k-1
    e*(2*k)+Q-c = 3*k-2 ∧
    (c-1+4*k-1)-(e*(2*k)+Q) = k := by
  dsimp
  constructor <;> ring

#print axioms local_budget_difference
#print axioms bilinear_expansion
#print axioms family_budget
#print axioms family_margins

end ResearchVerification.Friedland.TangentQuotientArithmetic
