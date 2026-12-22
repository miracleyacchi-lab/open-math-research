import StarGenericGrid0411
import StarGapTwoNativeZero0534
import StarGapTwoNativeLocalRows0534
import StarGapTwoNativeLocalAxes0534
import StarGapTwoLocalWitness0534
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_two_local_seed : Function.Surjective ((phys gap_twoP).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))).mulVec := by
  unfold gap_twoP
  rw [one_local_read gap_twoX gap_twoY gap_twoZ (by intro t i; simpa only [gap_twoY,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (gap_two_zero_nat.1 t i)) (by intro t i; simpa only [gap_twoZ,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (gap_two_zero_nat.2 t i))]
  let M := tangentMatrix gap_twoX gap_twoY gap_twoZ
  have he : ((M.submatrix GapTwoLocal.row id).submatrix (localRowEquiv 5 7) (localColEquiv 5 7 12)) =
      M.submatrix localRowIndex (localColEquiv 5 7 12) := by
    ext i j
    change M (GapTwoLocal.row (localRowEquiv 5 7 i)) (localColEquiv 5 7 12 j) =
      M (localRowIndex i) (localColEquiv 5 7 12 j)
    rw [gap_two_local_rows]
  change Function.Surjective (M.submatrix localRowIndex (localColEquiv 5 7 12)).mulVec
  rw [←he]
  apply submatrix_equiv_surj _ (localRowEquiv 5 7) (localColEquiv 5 7 12)
  unfold M gap_twoX gap_twoY gap_twoZ
  rw [gap_two_native_local_axes.1,gap_two_native_local_axes.2.1,gap_two_native_local_axes.2.2]
  exact GapTwoLocal.complex_witness


#print axioms gap_two_local_seed

end
end RectangularH3.StarBlocks0338
