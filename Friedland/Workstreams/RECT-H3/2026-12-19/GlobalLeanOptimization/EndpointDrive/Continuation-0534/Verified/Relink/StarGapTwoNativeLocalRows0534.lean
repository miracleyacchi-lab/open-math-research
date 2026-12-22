import StarLocalRead0411
import StarGapTwoLocalData0534

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_two_local_row_norm (u : Fin 140) : GapTwoLocal.rids[u.val]! =
    rowId 5 7 9 (localRowIndex ((localRowEquiv 5 7).symm u)) := by
  revert u
  decide +kernel

theorem gap_two_local_rows : ∀ i : LocRows 5 7, GapTwoLocal.row (localRowEquiv 5 7 i)=localRowIndex i := by
  intro i
  unfold GapTwoLocal.row
  rw [gap_two_local_row_norm,(localRowEquiv 5 7).symm_apply_apply,(rowId 5 7 9).symm_apply_apply]

#print axioms gap_two_local_rows

end
end RectangularH3.StarBlocks0338
