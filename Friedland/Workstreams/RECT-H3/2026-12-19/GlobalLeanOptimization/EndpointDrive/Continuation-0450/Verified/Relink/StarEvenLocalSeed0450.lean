import StarGenericGrid0411
import StarEvenNativeZero0450
import StarEvenNativeLocalRows0450
import StarEvenNativeLocalAxes0450
import StarEvenLocalWitness0411
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem even_local_seed : Function.Surjective ((phys evenP).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))).mulVec := by
  unfold evenP
  rw [one_local_read evenX evenY evenZ (by intro t i; simpa only [evenY,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (even_zero_nat.1 t i)) (by intro t i; simpa only [evenZ,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (even_zero_nat.2 t i))]
  let M := tangentMatrix evenX evenY evenZ
  have he : ((M.submatrix EvenLocal.row id).submatrix (localRowEquiv 8 9) (localColEquiv 8 9 18)) =
      M.submatrix localRowIndex (localColEquiv 8 9 18) := by
    ext i j
    change M (EvenLocal.row (localRowEquiv 8 9 i)) (localColEquiv 8 9 18 j) =
      M (localRowIndex i) (localColEquiv 8 9 18 j)
    rw [even_local_rows]
  change Function.Surjective (M.submatrix localRowIndex (localColEquiv 8 9 18)).mulVec
  rw [←he]
  apply submatrix_equiv_surj _ (localRowEquiv 8 9) (localColEquiv 8 9 18)
  unfold M evenX evenY evenZ
  rw [even_native_local_axes.1,even_native_local_axes.2.1,even_native_local_axes.2.2]
  exact EvenLocal.complex_witness


#print axioms even_local_seed

end
end RectangularH3.StarBlocks0338
