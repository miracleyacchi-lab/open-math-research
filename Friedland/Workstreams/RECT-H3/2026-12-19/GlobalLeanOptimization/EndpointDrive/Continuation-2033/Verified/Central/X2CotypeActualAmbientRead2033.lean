import X2CotypeRawOpen1352

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule

variable {K G : Type*} [Field K] {b : ℕ} {m : G → ℕ}

/-- Place the actual full-rank receiver, primary, secondary, and remaining
local witness banks in the original ambient variables. This does not
replace those banks by another generic triple of subspaces. -/
theorem x2_cotype_actual_ambient_read2033
    (U : G → Submodule K (Fin b → K)) (hU : ∀u,finrank K (U u) = m u) :
    ∃ x : CotypeCoord1352 G b m → K,
      ∀ u, ((cotypeOwnerRaw1352 u).map (eval x)).mulVecLin.range = U u := by
  classical
  let E (u : G) : (Fin (m u) → K) ≃ₗ[K] U u :=
    LinearEquiv.ofFinrankEq _ _ ((Module.finrank_fintype_fun_eq_card K).trans
      ((Fintype.card_fin (m u)).trans (hU u).symm))
  let L (u : G) := (U u).subtype.comp (E u).toLinearMap
  let x : CotypeCoord1352 G b m → K := fun q => (L q.1).toMatrix' q.2.1 q.2.2
  refine ⟨x,fun u => ?_⟩
  rw [cotype_owner_eval1352]
  have hL : (cotypeOwnerEval1352 x u).mulVecLin = L u := by
    apply LinearMap.ext
    intro y
    change (L u).toMatrix'.mulVec y = L u y
    exact LinearMap.toMatrix'_mulVec (L u) y
  rw [hL]
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact (E u v).property
  · intro hy
    obtain ⟨v,hv⟩ := (E u).surjective ⟨y,hy⟩
    exact ⟨v,congrArg Subtype.val hv⟩

#print axioms x2_cotype_actual_ambient_read2033
end RectangularH3.X2
