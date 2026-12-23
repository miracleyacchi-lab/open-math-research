import M16W4D9Q11N20L2Data1225
namespace RectangularH3.M16W4D9Q11N20L21225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem rows01b (j : Fin 33) :
    checkRow ⟨97+j.val,by have := j.isLt; omega⟩=true := by
  revert j
  decide +kernel
#print axioms rows01b
end RectangularH3.M16W4D9Q11N20L21225
