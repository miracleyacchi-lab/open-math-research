import StarLocalRead0411
import StarGapEvenLocalData0615

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_local_row_part0 (i : Fin 120) : GapEvenLocal.rids[0+i.val]! =
    rowId 5 12 14 (localRowIndex ((localRowEquiv 10 12).symm ⟨0+i.val,by have := i.isLt;omega⟩)) := by
  revert i
  decide +kernel

#print axioms gap_even_local_row_part0
end
end RectangularH3.StarBlocks0338
