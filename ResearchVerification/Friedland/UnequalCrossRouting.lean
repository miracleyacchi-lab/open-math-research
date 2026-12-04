import Mathlib

namespace ResearchVerification.Friedland

/-- Difference in the two normal dimensions, without truncation. -/
theorem unequalCrossDimensionDifference (a b r t u : ℤ) :
    ((a-t)*(b-t)-(r-t))-((a-u)*(b-u)-(r-u)) =
      (u-t)*(a+b-t-u-1) := by ring

/-- When both sources meet their active capacities, the paired bound is injective. -/
theorem unequalCrossCapacity (d e f g m : ℤ)
    (hE : d+e ≤ f+g+m) (hF : d ≤ f+m) (hG : e ≤ g+m) :
    min (d+e) (min (f+g+m) (min (e+f+m) (d+g+m))) = d+e := by
  apply min_eq_left
  exact le_min hE (le_min (by omega) (by omega))

/-- Perfect half-balanced family, with the even second axis written as 2*k. -/
theorem unequalHalfPerfect (m k : ℤ) :
    let a := 4*m+2
    let b := 2*k
    let c := 3*b-4*m
    let r := (2*m+1)*(3*k-2*m)
    r*(a+b+c-2) = a*b*c := by
  dsimp
  ring

/-- Both normal dimensions in the half-balanced family. -/
theorem unequalHalfDemands (m k : ℤ) :
    let a := 4*m+2
    let b := 2*k
    let r := (2*m+1)*(3*k-2*m)
    ((a-m)*(b-m)-(r-m) = m*(m-1)+2*m+k) ∧
    ((a-m-1)*(b-m-1)-(r-m-1) = m*(m+1)-2*m-k) := by
  dsimp
  constructor <;> ring

/-- The combined normal demand equals the two receiver capacities. -/
theorem unequalHalfBudget (m k : ℤ) :
    (m*(m-1)+2*m+k)+(m*(m+1)-2*m-k) = 2*m^2 := by ring

#print axioms unequalCrossDimensionDifference
#print axioms unequalCrossCapacity
#print axioms unequalHalfPerfect
#print axioms unequalHalfDemands
#print axioms unequalHalfBudget
end ResearchVerification.Friedland
