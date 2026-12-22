import StarLocalRead0411
import StarEvenLocalData0411

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem even_local_row_norm (u : Fin 190) : EvenLocal.rids[u.val]! =
    rowId 5 10 11 (localRowIndex ((localRowEquiv 8 9).symm u)) := by
  revert u
  decide +kernel

theorem even_local_rows : ∀ i : LocRows 8 9, EvenLocal.row (localRowEquiv 8 9 i)=localRowIndex i := by
  intro i
  unfold EvenLocal.row
  rw [even_local_row_norm,(localRowEquiv 8 9).symm_apply_apply,(rowId 5 10 11).symm_apply_apply]

#print axioms even_local_rows

end
end RectangularH3.StarBlocks0338
