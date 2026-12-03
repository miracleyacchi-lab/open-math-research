import Mathlib

namespace ResearchVerification

/-- If the reduced denominator is at most the first dimension,
the original or complementary remainder inequality holds. -/
theorem dualRemainderCoverage (a v d k : ℤ) (hv : v ≤ a) :
    k ≤ a - d - 1 ∨ v - k ≤ d := by
  omega

/-- Exact two-arm dimension balance preserves the local excess. -/
theorem rectangularGrowthBudget (a b t p R u q : ℤ)
    (h : p*u + q*t = a*u*t) :
    t*(a*(b+u)-(R+q))-p*(a+b+u-2) =
      t*(a*b-R)-p*(a+b-2) := by
  linear_combination -h

/-- Perfect dimension identity for the two-parameter family. -/
theorem dualGrowthFamilyPerfect (i n : ℤ) :
    let a := 5+5*i
    let b := 42+70*n
    let c := 30+70*i+55*n+125*i*n
    let r := 84+196*i+154*n+350*i*n
    r*(a+b+c-2)=a*b*c := by
  dsimp
  ring

end ResearchVerification
