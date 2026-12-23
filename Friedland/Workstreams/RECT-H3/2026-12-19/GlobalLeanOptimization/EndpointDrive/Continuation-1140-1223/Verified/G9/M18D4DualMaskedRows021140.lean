import M18D4DualMaskedData1140
namespace RectangularH3.M18D4DualMasked1140
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows02 (j : Fin 60) :
    checkRow ⟨120+j.val,by have := j.isLt; omega⟩=true := by
  revert j
  decide +kernel
#print axioms rows02
end RectangularH3.M18D4DualMasked1140
