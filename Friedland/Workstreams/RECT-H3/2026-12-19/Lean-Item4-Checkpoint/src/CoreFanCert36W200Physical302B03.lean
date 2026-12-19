import CoreFanCert36W200Packed302

namespace RectangularH3.FortyEight.SmallWide.Certificate36W200
open Matrix

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 17000 in
set_option maxHeartbeats 18000000 in
theorem physicalBlock302_3 (i : Fin 8) (j : Fin 57) :
    reduced.submatrix pick col ⟨24+i.val,by have hi := i.isLt; omega⟩ j =
      (pivotCols236.matrix : Matrix (Fin 57) (Fin 57) (ZMod 1009)) j ⟨24+i.val,by have hi := i.isLt; omega⟩ := by
  apply ZMod.val_injective
  change (reduced (pick _) (col j)).val = _
  rw [reduced, core_reduced_fast200]
  revert i j
  decide +kernel
#print axioms physicalBlock302_3

end RectangularH3.FortyEight.SmallWide.Certificate36W200
