import StarGapEvenNativeLocalRowsPart00615
import StarGapEvenNativeLocalRowsPart10615
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_local_row_norm (u : Fin 240) : GapEvenLocal.rids[u.val]! =
    rowId 5 12 14 (localRowIndex ((localRowEquiv 10 12).symm u)) := by
  have hu:=u.isLt
  by_cases h : u.val<120
  · exact rangeFin_get (fun t : Fin 240 => GapEvenLocal.rids[t.val]! = rowId 5 12 14 (localRowIndex ((localRowEquiv 10 12).symm t))) u 0 120 (by decide) (by omega) (by omega) gap_even_local_row_part0
  · exact rangeFin_get (fun t : Fin 240 => GapEvenLocal.rids[t.val]! = rowId 5 12 14 (localRowIndex ((localRowEquiv 10 12).symm t))) u 120 120 (by decide) (by omega) (by omega) gap_even_local_row_part1

theorem gap_even_local_rows : ∀ i : LocRows 10 12, GapEvenLocal.row (localRowEquiv 10 12 i)=localRowIndex i := by
  intro i
  unfold GapEvenLocal.row
  rw [gap_even_local_row_norm,(localRowEquiv 10 12).symm_apply_apply,(rowId 5 12 14).symm_apply_apply]

#print axioms gap_even_local_rows

end
end RectangularH3.StarBlocks0338
