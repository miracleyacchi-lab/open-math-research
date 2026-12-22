import Band91PairScalar1741

namespace RectangularH3.LowDeficit.BAND
open scoped BigOperators

/-- First nontrivial x-arm evaluation on the supplied physical pair column,
using the same raw y-labels as the original transpose tangent. -/
def physicalFirstXArm91 (t : Fin 134) (n : Fin 13 × Fin 13 → ZMod 1009) : ZMod 1009 :=
  ∑ j : Fin 13, raw91seed1.coordY t j * n (1,j)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 18000000 in
theorem donor91win0_first_arm_col0_exact1741 :
    physicalFirstXArm91 donor91win0 pair91seed1NumericCol0 = 220 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem initial0_first_arm_col0_exact1741 :
    physicalFirstXArm91 0 pair91seed1NumericCol0 = 104 := by
  decide +kernel

#print axioms donor91win0_first_arm_col0_exact1741
#print axioms initial0_first_arm_col0_exact1741
end RectangularH3.LowDeficit.BAND
