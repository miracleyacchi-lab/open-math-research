import X2CotypeOriginalPlanes1352

namespace RectangularH3.X2
open Module LinearMap Submodule

variable {G : Type*} {b : ℕ} {m : G → ℕ}

private abbrev cotypePlane1702 (x : CotypeCoord1352 G b m → ℂ) (u : G) :=
  LinearMap.range (cotypeOwnerEval1352 x u).mulVecLin

private theorem cotype_neighbor_dim1702
    (x : CotypeCoord1352 G b m → ℂ) (u : G)
    (h : finrank ℂ (cotypePlane1702 x u) = m u) :
    finrank ℂ ((Fin b → ℂ) ⧸ cotypePlane1702 x u) = finrank ℂ (Fin (b-m u) → ℂ) := by
  have hd := (cotypePlane1702 x u).finrank_quotient_add_finrank
  rw [h,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  omega

/-- An actual coordinate quotient of the original owner plane at the
shared ambient evaluation. The zero branch is outside the cotype rank
open and is never read as a projection there. -/
noncomputable def cotypeNeighborQuot1702
    (x : CotypeCoord1352 G b m → ℂ) (u : G) :
    (Fin b → ℂ) →ₗ[ℂ] (Fin (b-m u) → ℂ) :=
  if h : finrank ℂ (cotypePlane1702 x u) = m u then
    (LinearEquiv.ofFinrankEq _ _ (cotype_neighbor_dim1702 x u h)).toLinearMap.comp (cotypePlane1702 x u).mkQ
  else 0

/-- Supplies the genuine original neighboring kernel and actual onto map
for the same ambient point, not an independently chosen plane. -/
theorem cotype_neighbor_quot1702 (x : CotypeCoord1352 G b m → ℂ) (u : G)
    (h : finrank ℂ (cotypePlane1702 x u) = m u) :
    (cotypeNeighborQuot1702 x u).ker = cotypePlane1702 x u ∧ Function.Surjective (cotypeNeighborQuot1702 x u) := by
  rw [cotypeNeighborQuot1702,dif_pos h]
  let e : ((Fin b → ℂ) ⧸ cotypePlane1702 x u) ≃ₗ[ℂ] (Fin (b-m u) → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (cotype_neighbor_dim1702 x u h)
  change (e.toLinearMap.comp (cotypePlane1702 x u).mkQ).ker = cotypePlane1702 x u ∧
    Function.Surjective (e.toLinearMap.comp (cotypePlane1702 x u).mkQ)
  refine ⟨?_,e.surjective.comp (cotypePlane1702 x u).mkQ_surjective⟩
  ext v
  change e ((cotypePlane1702 x u).mkQ v) = 0 ↔ v ∈ cotypePlane1702 x u
  rw [show e ((cotypePlane1702 x u).mkQ v) = 0 ↔ (cotypePlane1702 x u).mkQ v = 0 from
    ⟨fun hz => e.injective (hz.trans e.map_zero.symm), fun hz => hz ▸ e.map_zero⟩]
  exact Submodule.Quotient.mk_eq_zero (cotypePlane1702 x u)

#print axioms cotype_neighbor_quot1702
end RectangularH3.X2
