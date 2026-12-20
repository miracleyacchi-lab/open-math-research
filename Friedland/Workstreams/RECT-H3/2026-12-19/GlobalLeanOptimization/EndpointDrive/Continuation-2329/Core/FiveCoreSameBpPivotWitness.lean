import FiveCoreSameBpLiteralReadback
import FiveCorePhysicalPivotModular

namespace RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
open Matrix
open RectH3.Generated.FiveCore_sameBp
open scoped BigOperators


def split : ∀ g : Bool, Fin (r g) ⊕ Fin (h g) ≃ Fin 6 × Fin (n g)
  | false => (@finSumFinEquiv 7 5).trans (@finProdFinEquiv 6 2).symm
  | true => (@finSumFinEquiv 7 5).trans (@finProdFinEquiv 6 2).symm

def pivotInt : Matrix (Fin 7) (Fin 7) ℤ :=
  physicalPivotBlock (x false) (y false) (split false)

theorem physical_pivot_int_readback (i j : Fin 7) :
    pivotInt i j = sourceRadial i (sourceRankCols j) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem original_target_pivot_nonzero :
    (pivotInt.map (Int.castRingHom ℂ)).det ≠ 0 := by
  apply physical_pivot_det_nonzero_of_checked_left_inverse pivotInt sourceRankInv
  have hB : pivotInt = sourceRadial.submatrix id sourceRankCols :=
    Matrix.ext physical_pivot_int_readback
  have hr : sourceRankRows = id := by decide +kernel
  have hc := sourceRankCheck
  rw [hr] at hc
  rw [hB]
  exact hc

theorem physical_int_radial_readback (i : Fin 7) (j : Fin 6 × Fin 2) :
    rawBlockRadials (x false) (y false) i j = sourceRadial i (finProdFinEquiv j) := by
  rcases j with ⟨j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem literal_sameBp_in_pivot_chart :
    Function.Injective (physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => physicalBlockChart (fun ν i => (x g ν i : ℂ))
        (fun ν j => (y g ν j : ℂ)) (split g)) selected false false).mulVec := by
  let f := Int.castRingHom ℂ
  have hn : (sourceDet : ℂ) ≠ 0 := Int.cast_ne_zero.mpr
    (fun h => sourceDetCheck (by simp [h]))
  have hdet : (physicalPivotBlock (fun ν i => (x false ν i : ℂ))
      (fun ν j => (y false ν j : ℂ)) (split false)).det ≠ 0 := by
    change (physicalPivotBlock (fun ν i => f (x false ν i))
      (fun ν j => f (y false ν j)) (split false)).det ≠ 0
    rw [← physicalPivotBlock_map f (x false) (y false) (split false)]
    change (f.mapMatrix pivotInt).det ≠ 0
    exact original_target_pivot_nonzero
  have hR : rawBlockRadials (fun ν i => (x false ν i : ℂ))
      (fun ν j => (y false ν j : ℂ)) * ((Q false).map f)ᵀ = 0 := by
    apply Matrix.ext
    intro i k
    have he := congrFun (congrFun (congrArg (fun A : Matrix (Fin 7) (Fin 5) ℤ =>
      A.map f) sourceAnnihilate) i) k
    change f (∑ j : Fin 12, sourceRadial i j * sourceF k j) = f 0 at he
    rw [map_sum, map_zero] at he
    let ef : Fin 6 × Fin (n false) ≃ Fin 12 := @finProdFinEquiv 6 (n false)
    have hz : (∑ j : Fin 6 × Fin (n false), f (sourceRadial i (ef j)) *
        f (sourceF k (ef j))) = 0 := by
      rw [ef.sum_comp (fun j => f (sourceRadial i j) * f (sourceF k j))]
      simpa only [map_mul] using he
    change (∑ j : Fin 6 × Fin (n false),
      ((x false i j.1 : ℂ) * (y false i j.2 : ℂ)) * f (sourceF k (ef j))) = 0
    calc
      _ = ∑ j : Fin 6 × Fin (n false), f (sourceRadial i (ef j)) * f (sourceF k (ef j)) := by
        apply Finset.sum_congr rfl
        intro j _
        have H := physical_int_radial_readback i j
        change x false i j.1 * y false i j.2 = sourceRadial i (ef j) at H
        exact congrArg (fun z : ℂ => z * f (sourceF k (ef j)))
          ((f.map_mul _ _).symm.trans (congrArg (fun c : ℤ => f c) H))
      _ = 0 := hz
  have hfree (j k : Fin 5) :
      (Q false).map f k (split false (.inr j)) =
        ((sourceDet : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)) j k := by
    have hz : Q false k (split false (.inr j)) =
        (sourceDet • (1 : Matrix (Fin 5) (Fin 5) ℤ)) j k := by
      fin_cases j <;> fin_cases k <;> decide +kernel
    change f (Q false k (split false (.inr j))) = _
    rw [hz]
    by_cases hj : j=k <;> simp [hj]
  exact local_physical_pair_of_checked_free
    (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ)) split
    (fun g => (Q g).map f) sourceDet false false selected hn hdet hR hfree
    actual_original_sameBp_pair_injective

#print axioms literal_sameBp_in_pivot_chart
end RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
