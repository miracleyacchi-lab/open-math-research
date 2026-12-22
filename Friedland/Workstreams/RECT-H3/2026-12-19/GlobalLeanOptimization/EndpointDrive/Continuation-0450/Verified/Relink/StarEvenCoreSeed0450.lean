import StarGenericGrid0411
import StarEvenNativeAxes0450
import StarFullRowSurj0450
import StarEvenCoreWitness0411
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem even_core_seed : Function.Surjective ((phys evenP).submatrix (row (.inl ())) (col (.inl ()))).mulVec := by
  unfold evenP
  rw [one_core_read]
  have hx : (fun t : Fin 18 => fun i : Fin 5 => evenX (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) i) =
      (fun t : Fin 18 => fun i : Fin 5 => (fx EvenCore.X t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (even_core_nat_read.1 t i)
  have hy : (fun t : Fin 18 => fun i : Fin 8 => evenY (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) (sumCoord 8 (.inl i))) =
      (fun t : Fin 18 => fun i : Fin 8 => (fx EvenCore.Y t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (even_core_nat_read.2.1 t i)
  have hz : (fun t : Fin 18 => fun i : Fin 9 => evenZ (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) (sumCoord 9 (.inl i))) =
      (fun t : Fin 18 => fun i : Fin 9 => (fx EvenCore.Z t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (even_core_nat_read.2.2 t i)
  rw [hx,hy,hz]
  let M := tangentMatrix (fun t : Fin 18 => fun i : Fin 5 => (fx EvenCore.X t i : ℂ))
    (fun t : Fin 18 => fun i : Fin 8 => (fx EvenCore.Y t i : ℂ))
    (fun t : Fin 18 => fun i : Fin 9 => (fx EvenCore.Z t i : ℂ))
  change Function.Surjective M.mulVec
  exact full_row_surj M EvenCore.row (rowId 5 8 9).symm EvenCore.complex_witness

#print axioms even_core_seed
end
end RectangularH3.StarBlocks0338
