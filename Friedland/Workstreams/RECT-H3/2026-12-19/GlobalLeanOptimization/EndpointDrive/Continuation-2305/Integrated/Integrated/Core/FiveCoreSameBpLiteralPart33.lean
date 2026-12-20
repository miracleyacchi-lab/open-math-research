import FiveCoreSameBpLiteralData

namespace RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
open RectH3.Generated.FiveCore_sameBp

set_option maxRecDepth 1024 in
theorem integer_readback_33 (i : Fin 11) (j : Fin 35) :
    physicalPairFinite x y Q selected false false (rows ⟨33+i.val, by omega⟩) (cols j) =
      cotangentInt ⟨33+i.val, by omega⟩ j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms integer_readback_33
end RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
