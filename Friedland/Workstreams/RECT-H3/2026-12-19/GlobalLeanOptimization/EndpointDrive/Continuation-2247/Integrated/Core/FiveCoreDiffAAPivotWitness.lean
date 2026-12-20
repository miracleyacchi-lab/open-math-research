import FiveCoreDiffAALiteralReadback

namespace RectangularH3.FiveCorePoles.Cotangent.DiffAAPhysical
open Matrix
open RectH3.Generated.FiveCore_diffAA
open scoped BigOperators

def split (_ : Fin 2) : Fin 4 ⊕ Fin 2 ≃ Fin 6 × Fin 1 :=
  finSumFinEquiv.trans (@finProdFinEquiv 6 1).symm

def pivotInt : Matrix (Fin 4) (Fin 4) ℤ :=
  physicalPivotBlock (x 1) (y 1) (split 1)

theorem physical_int_pivot_determinant : pivotInt.det = targetDet := by
  decide +kernel

theorem physical_int_radial_readback (i : Fin 4) (j : Fin 6 × Fin 1) :
    rawBlockRadials (x 1) (y 1) i j = targetRadial i (finProdFinEquiv j) := by
  rcases j with ⟨j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem literal_diffAA_in_pivot_chart :
    Function.Injective (physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => physicalBlockChart (fun ν i => (x g ν i : ℂ))
        (fun ν j => (y g ν j : ℂ)) (split g)) selected 0 1).mulVec := by
  let f := Int.castRingHom ℂ
  have hn : (targetDet : ℂ) ≠ 0 := Int.cast_ne_zero.mpr
    (fun h => targetDetCheck (by simp [h]))
  have hdet : (physicalPivotBlock (fun ν i => (x 1 ν i : ℂ))
      (fun ν j => (y 1 ν j : ℂ)) (split 1)).det ≠ 0 := by
    change (physicalPivotBlock (fun ν i => f (x 1 ν i))
      (fun ν j => f (y 1 ν j)) (split 1)).det ≠ 0
    rw [← physicalPivotBlock_map f (x 1) (y 1) (split 1)]
    change (f.mapMatrix pivotInt).det ≠ 0
    rw [← f.map_det,physical_int_pivot_determinant]
    exact hn
  have hR : rawBlockRadials (fun ν i => (x 1 ν i : ℂ))
      (fun ν j => (y 1 ν j : ℂ)) * ((Q 1).map f)ᵀ = 0 := by
    apply Matrix.ext
    intro i k
    have he := congrFun (congrFun (congrArg (fun A : Matrix (Fin 4) (Fin 2) ℤ =>
      A.map f) targetAnnihilate) i) k
    change f (∑ j : Fin 6, targetRadial i j * targetF k j) = f 0 at he
    rw [map_sum, map_zero] at he
    rw [← (finProdFinEquiv : Fin 6 × Fin 1 ≃ Fin 6).sum_comp] at he
    change (∑ j : Fin 6 × Fin 1,
      ((x 1 i j.1 : ℂ) * (y 1 i j.2 : ℂ)) * f (targetF k (finProdFinEquiv j))) = 0
    simp only [map_mul] at he
    simp_rw [← physical_int_radial_readback,rawBlockRadials,map_mul] at he
    exact he
  have hfree (j k : Fin 2) :
      (Q 1).map f k (split 1 (.inr j)) =
        ((targetDet : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) j k := by
    have hz : Q 1 k (split 1 (.inr j)) =
        (targetDet • (1 : Matrix (Fin 2) (Fin 2) ℤ)) j k := by
      fin_cases j <;> fin_cases k <;> decide +kernel
    change f (Q 1 k (split 1 (.inr j))) = _
    rw [hz]
    by_cases hj : j=k <;> simp [hj]
  exact local_physical_pair_of_checked_free
    (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ)) split
    (fun g => (Q g).map f) targetDet 0 1 selected hn hdet hR hfree
    actual_original_diffAA_pair_injective

#print axioms literal_diffAA_in_pivot_chart
end RectangularH3.FiveCorePoles.Cotangent.DiffAAPhysical
