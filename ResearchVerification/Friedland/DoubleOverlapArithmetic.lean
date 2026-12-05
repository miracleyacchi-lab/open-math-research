import Mathlib

namespace ResearchVerification.Friedland

/-- Both shared coordinates can be removed by dividing a quadratic factor. -/
theorem doubleSourceScalarRecovery {K : Type*} [Field K]
    (m00 m01 m10 m11 eps l mu k nu : K)
    (h00 : m00 + eps*l*m10 = 0)
    (h01 : m01 + eps*l*m11 = 0)
    (h10 : m10 + eps*k*m11 = 0) :
    m00 + eps*nu*m01 + eps*mu*m10 + eps^2*mu*nu*m11 =
      eps^2*(mu-l)*(nu-k)*m11 := by
  linear_combination h00 + eps*nu*h01 + eps*(mu-l)*h10

/-- Exact lower bound on the number of pivots needed in a receiver row. -/
theorem doubleOverlapCompanionBudget (load pivot privateSlots : ℤ) :
    load - pivot ≤ privateSlots ↔ load - privateSlots ≤ pivot := by omega

/-- Perfect-family arithmetic, without any division. -/
theorem doubleOverlapFamilyIdentity (n : ℤ) :
    let m := 8*n
    let a := 32*n+2
    let b := 22*n+4
    let c := 34*n+12
    let r := (16*n+1)*(17*n+6)
    r*(a+b+c-2) = a*b*c ∧
    (a-m)*(b-m)-(r-m) = 64*n^2+19*n+2 ∧
    (a-m-1)*(b-m-1)-(r-m-1) = 64*n^2-19*n-2 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- The new row and column footprints fit, whereas the preceding repeated
shared-row criterion fails in both orientations for n at least two. -/
theorem doubleOverlapFamilyFootprint (n : ℤ) (hn : 2 ≤ n) :
    26*n+2 ≤ 32*n+2 ∧ 22*n+3 ≤ 22*n+4 ∧
    22*n+4 < 24*n+2 ∧ 22*n+4 < 24*n+3 := by omega

end ResearchVerification.Friedland
