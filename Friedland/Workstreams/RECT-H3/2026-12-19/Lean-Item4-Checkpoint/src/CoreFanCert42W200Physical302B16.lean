import CoreFanCert42W200Packed302

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 17000 in
set_option maxHeartbeats 18000000 in
theorem physicalBlock302_16 (i : Fin 1) (j : Fin 65) :
    reduced.submatrix pick col ⟨64+i.val,by have hi := i.isLt; omega⟩ j =
      (pivotCols236.matrix : Matrix (Fin 65) (Fin 65) (ZMod 1009)) j ⟨64+i.val,by have hi := i.isLt; omega⟩ := by
  apply ZMod.val_injective
  change (reduced (pick _) (col j)).val = _
  rw [reduced, core_reduced_fast200]
  revert i j
  decide +kernel
#print axioms physicalBlock302_16

end RectangularH3.FortyEight.SmallWide.Certificate42W200
