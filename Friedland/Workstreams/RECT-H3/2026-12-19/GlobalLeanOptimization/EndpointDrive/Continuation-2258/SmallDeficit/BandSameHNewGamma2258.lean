import BandPhysicalArmsComplete1552
import BandGalePeriod2258

namespace RectangularH3.SmallDeficit
open Matrix Gale BandPilotGale BandCoordinate1458
open RectangularH3.BandCoordinate.Mixed1522
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

private theorem band_sameH_free2258 (a b : Fin 34) :
    fullN (e (.inr (columnEquiv (.inr a)))) b = if a = b then 1 else 0 := by
  simp only [fullN, Equiv.symm_apply_apply, Sum.elim_inr]
  have h := congrFun (congrFun freeTyped1522 a) b
  simpa only [Matrix.submatrix_apply,id_eq,Matrix.one_apply] using h

/-- Only the new Γ relation remains; the old exact physical pair and
all 17 marked-arm receipts are consumed without any new coefficient
readback or donor-pivot identity assumption. -/
theorem grid_13_13_95_of_sameH_new_gamma2258
    (Γ : Matrix (Fin 5) Big ℤ)
    (hRed : Function.Injective (galeReduced1422 Γ H).mulVec) :
    GridSpan 13 13 95 135 := by
  have hm := actual_gale_inj_of_factored1422 mark1532 Γ rawX rawY fullN H
    (fun f => e (.inr (columnEquiv (.inr f)))) band_sameH_free2258 actual_pair_kernel1522
    BandCoordinate1522.arms_complete1552 hRed
  have h := actual_gale_of_mod_injective1353 (p:=1009) mark1532 Γ rawX rawY hm
  have h' := gale_relabel (Equiv.refl (Fin 13)) (Equiv.refl (Fin 13)) labelEquiv.symm h
  let emb : Fin 17 ↪ Big := (finSumFinEquiv : Big ≃ Fin 17).symm.toEmbedding
  have hh := gale_subset2258 h' emb
  exact grid_13_13_95_of_gale17_2258 (emb.trans markEmb1522) _ _ _ hh

#print axioms grid_13_13_95_of_sameH_new_gamma2258
end RectangularH3.SmallDeficit
