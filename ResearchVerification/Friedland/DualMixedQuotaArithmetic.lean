import Mathlib

namespace ResearchVerification

-- Signed arithmetic only: this does not certify any geometric rank assertion.
theorem dual_mixed_near_cube_budget (s : ℤ) :
    (2*s+1)*(6*s+7)+(4*s+4)+1 = 12*(s+1)^2 ∧
    3*(24*(s+1)^2)-(6*s+7)*(12*s+10) = 2 ∧
    2*(24*(s+1)^2)-(4*s+4)*(12*s+10) = 8*s+8 ∧
    2*(2*s+1)+(8*s+8) = 12*s+10 := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

#print axioms dual_mixed_near_cube_budget

end ResearchVerification
