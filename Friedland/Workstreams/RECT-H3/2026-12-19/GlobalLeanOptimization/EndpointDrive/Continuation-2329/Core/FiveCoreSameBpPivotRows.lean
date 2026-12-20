import FiveCoreSameBpPivotWitness
import FiveCore_sameBpActualRowMaps
import FiveCorePhysicalPivotAnn
import FiveCoreSharedPhysicalRows

namespace RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
open Matrix
open RectH3.Generated.FiveCore_sameBp

theorem literal_sameBp_row_onto (i : Fin 6) (hi : selected i) :
    Function.Injective (physicalRowChart
      (physicalBlockChart (fun ν j => (x false ν j : ℂ))
        (fun ν j => (y false ν j : ℂ)) (split false)) i).mulVec := by
  let f := Int.castRingHom ℂ
  let q : Fin 6 × Fin (n false) ≃ Fin 12 := @finProdFinEquiv 6 (n false)
  have hn : (sourceDet : ℂ) ≠ 0 := Int.cast_ne_zero.mpr
    (fun h => sourceDetCheck (by simp [h]))
  have hdet : (physicalPivotBlock (fun ν j => f (x false ν j))
      (fun ν j => f (y false ν j)) (split false)).det ≠ 0 := by
    rw [← physicalPivotBlock_map f (x false) (y false) (split false)]
    exact original_target_pivot_nonzero
  have hA : rawBlockRadials (x false) (y false) = sourceRadial.submatrix id q :=
    Matrix.ext physical_int_radial_readback
  have hR : rawBlockRadials (fun ν j => f (x false ν j))
      (fun ν j => f (y false ν j)) * ((Q false).map f)ᵀ = 0 :=
    physical_radial_annihilate_of_literal f (x false) (y false) sourceRadial sourceF q
      hA sourceAnnihilate
  have hfree (j k : Fin 5) :
      (Q false).map f k (split false (.inr j)) =
        ((sourceDet : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)) j k := by
    have hz : Q false k (split false (.inr j)) =
        (sourceDet • (1 : Matrix (Fin 5) (Fin 5) ℤ)) j k := by
      fin_cases j <;> fin_cases k <;> decide +kernel
    change f (Q false k (split false (.inr j))) = _
    rw [hz]
    by_cases hj : j=k <;> simp [hj]
  have H := physicalBlockChart_of_free (fun ν j => f (x false ν j))
    (fun ν j => f (y false ν j)) (split false) ((Q false).map f) sourceDet hn hR hfree
  let d := (physicalPivotBlock (fun ν j => f (x false ν j))
    (fun ν j => f (y false ν j)) (split false)).det / (sourceDet : ℂ)
  have hd : d ≠ 0 := div_ne_zero hdet hn
  have hrow : Function.Injective (physicalRowChart ((Q false).map f) i).mulVec := by
    fin_cases i
    · change Function.Injective ((physicalRowChart (Q false) 0).map f).mulVec
      have he : physicalRowChart (Q false) 0 = actualRow0Int := by
        apply Matrix.ext
        intro j k
        fin_cases j <;> fin_cases k <;> decide +kernel
      rw [he]
      exact actualRow0_inj
    · change Function.Injective ((physicalRowChart (Q false) 1).map f).mulVec
      have he : physicalRowChart (Q false) 1 = actualRow1Int := by
        apply Matrix.ext
        intro j k
        fin_cases j <;> fin_cases k <;> decide +kernel
      rw [he]
      exact actualRow1_inj
    · change Function.Injective ((physicalRowChart (Q false) 2).map f).mulVec
      have he : physicalRowChart (Q false) 2 = actualRow2Int := by
        apply Matrix.ext
        intro j k
        fin_cases j <;> fin_cases k <;> decide +kernel
      rw [he]
      exact actualRow2_inj
    · change Function.Injective ((physicalRowChart (Q false) 3).map f).mulVec
      have he : physicalRowChart (Q false) 3 = actualRow3Int := by
        apply Matrix.ext
        intro j k
        fin_cases j <;> fin_cases k <;> decide +kernel
      rw [he]
      exact actualRow3_inj
    · change Function.Injective ((physicalRowChart (Q false) 4).map f).mulVec
      have he : physicalRowChart (Q false) 4 = actualRow4Int := by
        apply Matrix.ext
        intro j k
        fin_cases j <;> fin_cases k <;> decide +kernel
      rw [he]
      exact actualRow4_inj
    · have hf : ¬ selected (5 : Fin 6) := by decide +kernel
      exact (hf hi).elim
  change Function.Injective (physicalRowChart (physicalBlockChart
    (fun ν j => f (x false ν j)) (fun ν j => f (y false ν j)) (split false)) i).mulVec
  rw [H]
  change Function.Injective (d • physicalRowChart ((Q false).map f) i).mulVec
  intro v w h
  apply hrow
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec] at h
  funext k
  exact mul_left_cancel₀ hd (congrFun h k)

#print axioms literal_sameBp_row_onto
end RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
