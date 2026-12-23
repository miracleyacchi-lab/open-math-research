import M10W5D9Q13N19L5Data1225
namespace RectangularH3.M10W5D9Q13N19L51225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem rows01 (j : Fin 110) :
    checkRow ⟨115+j.val,by have := j.isLt; omega⟩=true := by
  revert j
  decide +kernel
#print axioms rows01
end RectangularH3.M10W5D9Q13N19L51225
