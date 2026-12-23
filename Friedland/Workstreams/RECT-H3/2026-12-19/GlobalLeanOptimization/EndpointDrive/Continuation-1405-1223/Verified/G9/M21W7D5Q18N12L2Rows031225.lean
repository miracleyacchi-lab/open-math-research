import M21W7D5Q18N12L2Data1225
namespace RectangularH3.M21W7D5Q18N12L21225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem rows03 (j : Fin 10) :
    checkRow ⟨165+j.val,by have := j.isLt; omega⟩=true := by
  revert j
  decide +kernel
#print axioms rows03
end RectangularH3.M21W7D5Q18N12L21225
