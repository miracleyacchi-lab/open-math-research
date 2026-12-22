import StarGenericGrid0411
import StarGapEvenNativeZero0615
import StarGapEvenNativeLocalRows0615
import StarGapEvenNativeLocalAxes0615
import StarGapEvenLocalWitness0615
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_local_seed : Function.Surjective ((phys gap_evenP).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))).mulVec := by
  unfold gap_evenP
  rw [one_local_read gap_evenX gap_evenY gap_evenZ (by intro t i; simpa only [gap_evenY,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (gap_even_zero_nat.1 t i)) (by intro t i; simpa only [gap_evenZ,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (gap_even_zero_nat.2 t i))]
  let M := tangentMatrix gap_evenX gap_evenY gap_evenZ
  have he : ((M.submatrix GapEvenLocal.row id).submatrix (localRowEquiv 10 12) (localColEquiv 10 12 24)) =
      M.submatrix localRowIndex (localColEquiv 10 12 24) := by
    ext i j
    change M (GapEvenLocal.row (localRowEquiv 10 12 i)) (localColEquiv 10 12 24 j) =
      M (localRowIndex i) (localColEquiv 10 12 24 j)
    rw [gap_even_local_rows]
  change Function.Surjective (M.submatrix localRowIndex (localColEquiv 10 12 24)).mulVec
  rw [←he]
  apply submatrix_equiv_surj _ (localRowEquiv 10 12) (localColEquiv 10 12 24)
  unfold M gap_evenX gap_evenY gap_evenZ
  rw [gap_even_native_local_axes.1,gap_even_native_local_axes.2.1,gap_even_native_local_axes.2.2]
  exact GapEvenLocal.complex_witness


#print axioms gap_even_local_seed

end
end RectangularH3.StarBlocks0338
