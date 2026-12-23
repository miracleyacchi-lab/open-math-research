import M21W7D21Q18N48L8Data1225
namespace RectangularH3.M21W7D21Q18N48L81225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem rows08 (j : Fin 55) :
    checkRow ⟨440+j.val,by have := j.isLt; omega⟩=true := by
  revert j
  decide +kernel
#print axioms rows08
end RectangularH3.M21W7D21Q18N48L81225
