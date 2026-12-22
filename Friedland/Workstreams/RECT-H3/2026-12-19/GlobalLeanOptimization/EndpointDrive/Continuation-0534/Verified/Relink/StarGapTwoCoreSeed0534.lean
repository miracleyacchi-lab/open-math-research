import StarGenericGrid0411
import StarGapTwoNativeAxes0534
import StarFullRowSurj0450
import StarGapTwoCoreWitness0534
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_two_core_seed : Function.Surjective ((phys gap_twoP).submatrix (row (.inl ())) (col (.inl ()))).mulVec := by
  unfold gap_twoP
  rw [one_core_read]
  have hx : (fun t : Fin 12 => fun i : Fin 5 => gap_twoX (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) i) =
      (fun t : Fin 12 => fun i : Fin 5 => (fx GapTwoCore.X t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (gap_two_core_nat_read.1 t i)
  have hy : (fun t : Fin 12 => fun i : Fin 5 => gap_twoY (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) (sumCoord 5 (.inl i))) =
      (fun t : Fin 12 => fun i : Fin 5 => (fx GapTwoCore.Y t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (gap_two_core_nat_read.2.1 t i)
  have hz : (fun t : Fin 12 => fun i : Fin 7 => gap_twoZ (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) (sumCoord 7 (.inl i))) =
      (fun t : Fin 12 => fun i : Fin 7 => (fx GapTwoCore.Z t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (gap_two_core_nat_read.2.2 t i)
  rw [hx,hy,hz]
  let M := tangentMatrix (fun t : Fin 12 => fun i : Fin 5 => (fx GapTwoCore.X t i : ℂ))
    (fun t : Fin 12 => fun i : Fin 5 => (fx GapTwoCore.Y t i : ℂ))
    (fun t : Fin 12 => fun i : Fin 7 => (fx GapTwoCore.Z t i : ℂ))
  change Function.Surjective M.mulVec
  exact full_row_surj M GapTwoCore.row (rowId 5 5 7).symm GapTwoCore.complex_witness

#print axioms gap_two_core_seed
end
end RectangularH3.StarBlocks0338
