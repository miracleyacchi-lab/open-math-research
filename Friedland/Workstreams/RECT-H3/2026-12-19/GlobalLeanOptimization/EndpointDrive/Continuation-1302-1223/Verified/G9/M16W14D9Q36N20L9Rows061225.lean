import M16W14D9Q36N20L9Data1225
namespace RectangularH3.M16W14D9Q36N20L91225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem rows06 (j : Fin 65) :
    checkRow ⟨390+j.val,by have := j.isLt; omega⟩=true := by
  revert j
  decide +kernel
#print axioms rows06
end RectangularH3.M16W14D9Q36N20L91225
