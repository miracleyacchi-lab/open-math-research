import StarLocalRead0411
import StarGapEvenLocalData0615

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_local_row_part1 (i : Fin 120) : GapEvenLocal.rids[120+i.val]! =
    rowId 5 12 14 (localRowIndex ((localRowEquiv 10 12).symm ⟨120+i.val,by have := i.isLt;omega⟩)) := by
  revert i
  decide +kernel

#print axioms gap_even_local_row_part1
end
end RectangularH3.StarBlocks0338
