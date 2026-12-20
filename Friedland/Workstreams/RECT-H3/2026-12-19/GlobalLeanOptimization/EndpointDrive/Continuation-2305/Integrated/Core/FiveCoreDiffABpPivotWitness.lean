import FiveCoreDiffABpLiteralReadback
import FiveCorePhysicalPivotModular

namespace RectangularH3.FiveCorePoles.Cotangent.DiffABpPhysical
open Matrix
open RectH3.Generated.FiveCore_diffABp
open scoped BigOperators


def split : ∀ g : Bool, Fin (r g) ⊕ Fin (h g) ≃ Fin 6 × Fin (n g)
  | false => (@finSumFinEquiv 4 2).trans (@finProdFinEquiv 6 1).symm
  | true => (@finSumFinEquiv 7 5).trans (@finProdFinEquiv 6 2).symm

def pivotInt : Matrix (Fin 7) (Fin 7) ℤ :=
  physicalPivotBlock (x true) (y true) (split true)

theorem physical_pivot_int_readback (i j : Fin 7) :
    pivotInt i j = targetRadial i (targetRankCols j) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem original_target_pivot_nonzero :
    (pivotInt.map (Int.castRingHom ℂ)).det ≠ 0 := by
  apply physical_pivot_det_nonzero_of_checked_left_inverse pivotInt targetRankInv
  have hB : pivotInt = targetRadial.submatrix id targetRankCols :=
    Matrix.ext physical_pivot_int_readback
  have hr : targetRankRows = id := by decide +kernel
  have hc := targetRankCheck
  rw [hr] at hc
  rw [hB]
  exact hc

theorem physical_int_radial_readback (i : Fin 7) (j : Fin 6 × Fin 2) :
    rawBlockRadials (x true) (y true) i j = targetRadial i (finProdFinEquiv j) := by
  rcases j with ⟨j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem literal_diffABp_in_pivot_chart :
    Function.Injective (physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => physicalBlockChart (fun ν i => (x g ν i : ℂ))
        (fun ν j => (y g ν j : ℂ)) (split g)) selected false true).mulVec := by
  let f := Int.castRingHom ℂ
  have hn : (targetDet : ℂ) ≠ 0 := Int.cast_ne_zero.mpr
    (fun h => targetDetCheck (by simp [h]))
  have hdet : (physicalPivotBlock (fun ν i => (x true ν i : ℂ))
      (fun ν j => (y true ν j : ℂ)) (split true)).det ≠ 0 := by
    change (physicalPivotBlock (fun ν i => f (x true ν i))
      (fun ν j => f (y true ν j)) (split true)).det ≠ 0
    rw [← physicalPivotBlock_map f (x true) (y true) (split true)]
    change (f.mapMatrix pivotInt).det ≠ 0
    exact original_target_pivot_nonzero
  have hR : rawBlockRadials (fun ν i => (x true ν i : ℂ))
      (fun ν j => (y true ν j : ℂ)) * ((Q true).map f)ᵀ = 0 := by
    apply Matrix.ext
    intro i k
    have he := congrFun (congrFun (congrArg (fun A : Matrix (Fin 7) (Fin 5) ℤ =>
      A.map f) targetAnnihilate) i) k
    change f (∑ j : Fin 12, targetRadial i j * targetF k j) = f 0 at he
    rw [map_sum, map_zero] at he
    let ef : Fin 6 × Fin (n true) ≃ Fin 12 := @finProdFinEquiv 6 (n true)
    have hz : (∑ j : Fin 6 × Fin (n true), f (targetRadial i (ef j)) *
        f (targetF k (ef j))) = 0 := by
      rw [ef.sum_comp (fun j => f (targetRadial i j) * f (targetF k j))]
      simpa only [map_mul] using he
    change (∑ j : Fin 6 × Fin (n true),
      ((x true i j.1 : ℂ) * (y true i j.2 : ℂ)) * f (targetF k (ef j))) = 0
    calc
      _ = ∑ j : Fin 6 × Fin (n true), f (targetRadial i (ef j)) * f (targetF k (ef j)) := by
        apply Finset.sum_congr rfl
        intro j _
        have H := physical_int_radial_readback i j
        change x true i j.1 * y true i j.2 = targetRadial i (ef j) at H
        exact congrArg (fun z : ℂ => z * f (targetF k (ef j)))
          ((f.map_mul _ _).symm.trans (congrArg (fun c : ℤ => f c) H))
      _ = 0 := hz
  have hfree (j k : Fin 5) :
      (Q true).map f k (split true (.inr j)) =
        ((targetDet : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)) j k := by
    have hz : Q true k (split true (.inr j)) =
        (targetDet • (1 : Matrix (Fin 5) (Fin 5) ℤ)) j k := by
      fin_cases j <;> fin_cases k <;> decide +kernel
    change f (Q true k (split true (.inr j))) = _
    rw [hz]
    by_cases hj : j=k <;> simp [hj]
  exact local_physical_pair_of_checked_free
    (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ)) split
    (fun g => (Q g).map f) targetDet false true selected hn hdet hR hfree
    actual_original_diffABp_pair_injective

#print axioms literal_diffABp_in_pivot_chart
end RectangularH3.FiveCorePoles.Cotangent.DiffABpPhysical
