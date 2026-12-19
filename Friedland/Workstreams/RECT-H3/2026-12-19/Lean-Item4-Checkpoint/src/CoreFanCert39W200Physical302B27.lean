import CoreFanCert39W200Packed302

namespace RectangularH3.FortyEight.SmallWide.Certificate39W200
open Matrix

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 17000 in
set_option maxHeartbeats 18000000 in
theorem physicalBlock302_27 (i : Fin 4) (j : Fin 152) :
    reduced.submatrix pick col ⟨108+i.val,by have hi := i.isLt; omega⟩ j =
      (pivotCols236.matrix : Matrix (Fin 152) (Fin 152) (ZMod 1009)) j ⟨108+i.val,by have hi := i.isLt; omega⟩ := by
  apply ZMod.val_injective
  change (reduced (pick _) (col j)).val = _
  rw [reduced, core_reduced_fast200]
  revert i j
  decide +kernel
#print axioms physicalBlock302_27

end RectangularH3.FortyEight.SmallWide.Certificate39W200
