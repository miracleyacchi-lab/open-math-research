import StarGapEvenNativeLocalRows0615
import StarGapEvenNativeZero0615
import StarGapEvenNativeLocalAxes0615
import StarLocalDigitBound0615
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033

theorem gap_even_local_digit_bound (u : Fin 240) (z : ℕ) (_ : z<240) :
    digit 5 12 14 29 GapEvenLocal.X GapEvenLocal.Y GapEvenLocal.Z GapEvenLocal.R
      (GapEvenLocal.row u).1 (GapEvenLocal.row u).2.1 (GapEvenLocal.row u).2.2 z <8192 := by
  have hu : GapEvenLocal.row u=localRowIndex ((localRowEquiv 10 12).symm u) := by
    have h := gap_even_local_rows ((localRowEquiv 10 12).symm u)
    rwa [(localRowEquiv 10 12).apply_symm_apply] at h
  rw [hu]
  apply local_digit_bound_twenty_nine0615
  intro t ht
  let t0 : Fin 24 := ⟨t.val,ht⟩
  rcases (localRowEquiv 10 12).symm u with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩
  · right
    change fx GapEvenLocal.Z t (sumCoord 12 (.inr k))=0
    rw [←gap_even_native_local_axes.2.2]
    exact gap_even_zero_nat.2 t0 k
  · left
    change fx GapEvenLocal.Y t (sumCoord 10 (.inr j))=0
    rw [←gap_even_native_local_axes.2.1]
    exact gap_even_zero_nat.1 t0 j
  · left
    change fx GapEvenLocal.Y t (sumCoord 10 (.inr j))=0
    rw [←gap_even_native_local_axes.2.1]
    exact gap_even_zero_nat.1 t0 j

#print axioms gap_even_local_digit_bound
end RectangularH3.StarBlocks0338
