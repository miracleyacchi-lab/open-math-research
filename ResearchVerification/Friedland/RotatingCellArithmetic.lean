import Mathlib

namespace ResearchVerification.Friedland.RotatingCellArithmetic

/-- Unclipped kernel budget for even column dimension. -/
theorem even_budget (a d c : ℤ) :
    a*(2*d)*c - (a*d)*(a+2*d+c-2) = a*d*(c-a-2*d+2) := by
  ring

/-- Unclipped odd-column kernel budget, including repeated-factor loss. -/
theorem odd_budget (a d c m : ℤ) :
    d*(a*(c-a-2*(d-1))-2*m)+(a-m)*(c-m)-a*d =
      a*(2*d+1)*c-(a*d+m)*(a+2*d+c-1)+m*(m-1) := by
  ring

/-- Perfect-budget parameters and the column-root capacity gap. -/
theorem perfect_family (d : ℤ) :
    let q := d^2-1
    let a := q*(3*d-2)
    let b := 2*d
    let c := a+4*d-2
    let r := a*d+q
    r*(a+b+c-2)=a*b*c ∧
    c-1-d*(c-a-1)=(d-1)*(3*d^2-3*d+1) := by
  dsimp
  constructor <;> ring

#print axioms even_budget
#print axioms odd_budget
#print axioms perfect_family

end ResearchVerification.Friedland.RotatingCellArithmetic
