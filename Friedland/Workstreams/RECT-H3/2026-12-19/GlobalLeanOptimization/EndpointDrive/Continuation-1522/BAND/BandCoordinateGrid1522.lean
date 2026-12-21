import BandCoordinatePairFull1522
import BandPilotGaleMod1422
namespace RectangularH3.BandCoordinate1458
open Matrix Gale BandPilotGale
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
def mark1532 : Big → Fin 118 ⊕ Fin 17 := fun t => .inr (finSumFinEquiv t)
def markEmb1522 : Big ↪ Fin 135 where
  toFun t := labelEquiv (mark1532 t)
  inj' := fun _ _ h => finSumFinEquiv.injective (Sum.inr.inj (labelEquiv.injective h))
private theorem l_read1522 : (fun r t => (lInt r t : ℂ)) = coeff12 := by
  funext r t
  cases t with
  | inl i => by_cases h : i=r <;> simp [lInt,coeff12,h]
  | inr i =>
    unfold lInt coeff12
    simp only [Sum.elim_inr,Int.cast_natCast]
    rfl
private theorem full_free1522 (a b : Fin 34) :
    fullN (e (.inr (columnEquiv (.inr a)))) b = if a = b then 1 else 0 := by
  simp only [fullN, Equiv.symm_apply_apply, Sum.elim_inr]
  have h := congrFun (congrFun freeTyped1522 a) b
  simpa only [Matrix.submatrix_apply,id_eq,Matrix.one_apply] using h

/-- The true 135-label pair has already been discharged; only the 17 physical
marked arms and the single reduced relation remain. -/
theorem grid_13_13_95_of_coordinate_arms1522
    (H : Big → Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (hArm : ∀ t z, armsZero1422 rawX rawY (mark1532 t)
      (fun j i => fullN.mulVec z (j,i)) → ∃ w, z = (H t).mulVec w)
    (hRed : Function.Injective (galeReduced1422 lInt H).mulVec) :
    GridSpan 13 13 95 135 := by
  have hm := actual_gale_inj_of_factored1422 mark1532 lInt rawX rawY fullN H
    (fun f => e (.inr (columnEquiv (.inr f)))) full_free1522 actual_pair_kernel1522 hArm hRed
  have h := actual_gale_of_mod_injective1353 (p:=1009) mark1532 lInt rawX rawY hm
  rw [l_read1522] at h
  have h' := gale_relabel (Equiv.refl (Fin 13)) (Equiv.refl (Fin 13)) labelEquiv.symm h
  exact grid_13_13_95_of_one_gale_witness1422 ⟨markEmb1522, _, _, h'⟩
#print axioms grid_13_13_95_of_coordinate_arms1522
end RectangularH3.BandCoordinate1458
