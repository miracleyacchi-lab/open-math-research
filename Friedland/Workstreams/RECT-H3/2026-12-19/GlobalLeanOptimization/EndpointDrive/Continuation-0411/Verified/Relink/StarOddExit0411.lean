import StarOddNativeInputs0411
import StarCrossRead0411
import StarOddCoreWitness0338
import StarOddLocalWitness0338
import FiveBottomRank0338

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem odd_core_seed : Function.Surjective ((phys oddP).submatrix (row (.inl ())) (col (.inl ()))).mulVec := by
  unfold oddP
  rw [one_core_read]
  have hx : (fun t : Fin 6 => fun i : Fin 5 => oddX (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) i) =
      (fun t : Fin 6 => fun i : Fin 5 => (fx OddCore.X t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (odd_core_nat_read.1 t i)
  have hy : (fun t : Fin 6 => fun i : Fin 3 => oddY (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) (sumCoord 3 (.inl i))) =
      (fun t : Fin 6 => fun i : Fin 3 => (fx OddCore.Y t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (odd_core_nat_read.2.1 t i)
  have hz : (fun t : Fin 6 => fun i : Fin 4 => oddZ (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) (sumCoord 4 (.inl i))) =
      (fun t : Fin 6 => fun i : Fin 4 => (fx OddCore.Z t i : ℂ)) := by
    funext t i
    exact congrArg (fun q : ℕ => (q : ℂ)) (odd_core_nat_read.2.2 t i)
  rw [hx,hy,hz]
  let M := tangentMatrix (fun t : Fin 6 => fun i : Fin 5 => (fx OddCore.X t i : ℂ))
    (fun t : Fin 6 => fun i : Fin 3 => (fx OddCore.Y t i : ℂ))
    (fun t : Fin 6 => fun i : Fin 4 => (fx OddCore.Z t i : ℂ))
  have he : ((M.submatrix OddCore.row id).submatrix (rowId 5 3 4) (Equiv.refl _))=M := by
    ext i j
    change M (OddCore.row (rowId 5 3 4 i)) j=M i j
    rw [odd_core_row_read]
  change Function.Surjective M.mulVec
  rw [←he]
  exact submatrix_equiv_surj _ (rowId 5 3 4) (Equiv.refl _) OddCore.complex_witness

theorem odd_local_seed : Function.Surjective ((phys oddP).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))).mulVec := by
  unfold oddP
  rw [one_local_read oddX oddY oddZ (by intro t i; simpa only [oddY,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (odd_zero_nat.1 t i)) (by intro t i; simpa only [oddZ,Nat.cast_zero] using congrArg (fun q : ℕ => (q : ℂ)) (odd_zero_nat.2 t i))]
  let M := tangentMatrix oddX oddY oddZ
  have he : ((M.submatrix OddLocal.row id).submatrix (localRowEquiv 3 4) (localColEquiv 3 4 6)) =
      M.submatrix localRowIndex (localColEquiv 3 4 6) := by
    ext i j
    change M (OddLocal.row (localRowEquiv 3 4 i)) (localColEquiv 3 4 6 j) =
      M (localRowIndex i) (localColEquiv 3 4 6 j)
    rw [odd_local_rows]
  change Function.Surjective (M.submatrix localRowIndex (localColEquiv 3 4 6)).mulVec
  rw [←he]
  exact submatrix_equiv_surj _ (localRowEquiv 3 4) (localColEquiv 3 4 6) OddLocal.complex_witness

theorem odd_star_grid {n : ℕ} : GridSpan 5 (3+n*2) (4+n*2) (6+n*5) :=
  grid_of_star_seeds oddP odd_core_seed odd_local_seed (crossFrom 3 4 6) (actual_cross_seed 3 4 6)

theorem odd_five_bottom_grid {m : ℕ} (hm : 5≤m) : GridSpan 5 (2*m+1) (2*m+2) (expected 5 (2*m+1) (2*m+2)) := by
  rw [expected_five_bottom_odd0338 hm]
  have h := odd_star_grid (n:=m-1)
  convert h using 1 <;> omega

#print axioms odd_core_seed
#print axioms odd_local_seed
#print axioms odd_star_grid
#print axioms odd_five_bottom_grid
end
end RectangularH3.StarBlocks0338
