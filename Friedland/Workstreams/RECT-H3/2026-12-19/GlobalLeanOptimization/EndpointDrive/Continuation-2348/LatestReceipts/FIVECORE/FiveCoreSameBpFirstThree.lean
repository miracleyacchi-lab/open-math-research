import FiveCoreSameBpPivotWitness
import FiveCore_sameBpActualRowMaps
import FiveCorePhysicalPivotAnn
import FiveCoreFirstThreePhysical

namespace RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
open Matrix
open RectH3.Generated.FiveCore_sameBp

theorem literal_sameBp_first_three_onto :
    Function.Surjective (physicalFirstThreeRows
      (physicalBlockChart (fun ν j => (x false ν j : ℂ))
        (fun ν j => (y false ν j : ℂ)) (split false))).mulVec := by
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
  change Function.Surjective
    (physicalFirstThreeRows (physicalBlockChart (fun ν j => f (x false ν j))
      (fun ν j => f (y false ν j)) (split false))).mulVec
  rw [H]
  change Function.Surjective (d • physicalFirstThreeRows ((Q false).map f)).mulVec
  apply physical_onto_smul _ d hd
  let col (j : Fin 5) : Fin 3 × Fin 2 :=
    (@finProdFinEquiv 3 2).symm (Fin.castLE (by decide : 5 ≤ 3*2) j)
  apply physical_onto_of_square_columns _ col
  let A : Matrix (Fin 5) (Fin 5) ℤ := (physicalFirstThreeRows (Q false)).submatrix id col
  have hZ : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0 := by decide +kernel
  have hI : A.det ≠ 0 := by
    intro h
    apply hZ
    change ((Int.castRingHom (ZMod 1009)).mapMatrix A).det = 0
    rw [← (Int.castRingHom (ZMod 1009)).map_det A,h,map_zero]
  change (f.mapMatrix A).det ≠ 0
  rw [← f.map_det A]
  exact Int.cast_ne_zero.mpr hI

#print axioms literal_sameBp_first_three_onto
end RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
