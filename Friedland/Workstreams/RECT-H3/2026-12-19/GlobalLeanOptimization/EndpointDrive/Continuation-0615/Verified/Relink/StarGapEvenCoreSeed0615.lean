import StarGenericGrid0411
import StarGapEvenNativeAxes0615
import StarFullRowSurj0450
import StarGapEvenCoreWitness0615
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_core_seed : Function.Surjective ((phys gap_evenP).submatrix (row (.inl ())) (col (.inl ()))).mulVec := by
  unfold gap_evenP
  rw [one_core_read]
  have hx : (fun t : Fin 24 => fun i : Fin 5 => gap_evenX (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) i) =
      (fun t : Fin 24 => fun i : Fin 5 => (fx GapEvenCore.X t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (gap_even_core_nat_read.1 t i)
  have hy : (fun t : Fin 24 => fun i : Fin 10 => gap_evenY (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) (sumCoord 10 (.inl i))) =
      (fun t : Fin 24 => fun i : Fin 10 => (fx GapEvenCore.Y t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (gap_even_core_nat_read.2.1 t i)
  have hz : (fun t : Fin 24 => fun i : Fin 12 => gap_evenZ (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) (sumCoord 12 (.inl i))) =
      (fun t : Fin 24 => fun i : Fin 12 => (fx GapEvenCore.Z t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (gap_even_core_nat_read.2.2 t i)
  rw [hx,hy,hz]
  let M := tangentMatrix (fun t : Fin 24 => fun i : Fin 5 => (fx GapEvenCore.X t i : ℂ))
    (fun t : Fin 24 => fun i : Fin 10 => (fx GapEvenCore.Y t i : ℂ))
    (fun t : Fin 24 => fun i : Fin 12 => (fx GapEvenCore.Z t i : ℂ))
  change Function.Surjective M.mulVec
  exact full_row_surj M GapEvenCore.row (rowId 5 10 12).symm GapEvenCore.complex_witness

#print axioms gap_even_core_seed
end
end RectangularH3.StarBlocks0338
