import Mathlib

namespace ResearchVerification.Friedland

/-- Arithmetic count of the selected pure-token row equations. -/
theorem tensorGraphDual_rowCount (b c r d T : ℤ) :
    d*c+(b-d)*d+r-d+T = r+d*(b+c-2)-d*(d-1)+T := by
  ring

/-- The difference of successive necessary pure-token demands. -/
theorem tensorGraphDual_demandDiff (b c r d : ℤ) :
    (b*c-r-(d+1)*(b+c-2)+(d+1)*d)-
      (b*c-r-d*(b+c-2)+d*(d-1)) = 2*d-(b+c-2) := by
  ring

/-- Complement edge count, not the geometric duality theorem. -/
theorem tensorGraphDual_complementCount (H C M N e : ℤ) :
    H*C-(M*N-e)+(M*N-H*C) = e := by
  ring

/-- Perfect parameter count for the obstruction family. -/
theorem tensorGraphDual_familyPerfect (n t : ℤ) :
    let a := 4*n
    let b := (2*n-1)*t
    let c := (a-3)*b-(a-2)
    let r := 2*n*((a-3)*t-2)
    r*(a+b+c-2) = a*b*c := by
  dsimp
  ring

/-- Singleton kernel and double receiver capacity in the family. -/
theorem tensorGraphDual_familyCapacity (n t : ℤ) :
    let a := 4*n
    let b := (2*n-1)*t
    let r := 2*n*((a-3)*t-2)
    (a-1)*(b-1)-(r-1) = t+2 ∧
      2-((a-2)*(b-2)-(r-2)) = (2*n-2)*(t+2) := by
  dsimp
  constructor <;> ring

/-- The number of singleton groups is a fixed multiple of the double groups. -/
theorem tensorGraphDual_familyGroups (n t : ℤ) :
    let a := 4*n
    let b := (2*n-1)*t
    let c := (a-3)*b-(a-2)
    let r := 2*n*((a-3)*t-2)
    (2*n-2)*(r-c) = 2*c-r := by
  dsimp
  ring

#print axioms tensorGraphDual_rowCount
#print axioms tensorGraphDual_demandDiff
#print axioms tensorGraphDual_complementCount
#print axioms tensorGraphDual_familyPerfect
#print axioms tensorGraphDual_familyCapacity
#print axioms tensorGraphDual_familyGroups

end ResearchVerification.Friedland
