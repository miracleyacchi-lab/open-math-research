import SharedSpineActualPureRadical

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap

/-- The actual mixed Hessian, as a linear map to the velocity dual. -/
def actual_hessian_operator {a b : ℕ} (F : Dual ℂ (Pair a b)) :
    Vel a b →ₗ[ℂ] Dual ℂ (Vel a b) where
  toFun := hessianForm F
  map_add' ρ σ := by
    apply LinearMap.ext
    intro η
    change F (pairD (ρ.1 + σ.1) η.1 (ρ.2 + σ.2) η.2) =
      F (pairD ρ.1 η.1 ρ.2 η.2) + F (pairD σ.1 η.1 σ.2 η.2)
    rw [← map_add]
    congr 1
    funext i j
    simp only [pairD,Pi.add_apply]
    ring
  map_smul' t ρ := by
    apply LinearMap.ext
    intro η
    change F (pairD (t • ρ.1) η.1 (t • ρ.2) η.2) =
      t • F (pairD ρ.1 η.1 ρ.2 η.2)
    rw [← map_smul]
    congr 1
    funext i j
    simp only [pairD,Pi.smul_apply,smul_eq_mul]
    ring

theorem actual_hessian_operator_symmetric {a b : ℕ} (F : Dual ℂ (Pair a b)) (ρ η : Vel a b) :
    actual_hessian_operator F ρ η = actual_hessian_operator F η ρ := by
  change F (pairD ρ.1 η.1 ρ.2 η.2) = F (pairD η.1 ρ.1 η.2 ρ.2)
  congr 1
  funext i j
  simp only [pairD]
  ring

/-- The local part of the same contact movement in PROOF.md. A prescribed
value Q of ŨF_i annihilating the actual raw J_i is realized by the
original pair and third velocities, simultaneously, not by a free
covector on the pair tangent. -/
theorem actual_local_contact_movement {a b c : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b)) (U : Submodule ℂ (Vel a b))
    (Q : Dual ℂ (Pair a b))
    (hQ : ∀ ρ : U, ρ ∈ actualRawJ x y z T U →
      Q (pairD x ρ.val.1 y ρ.val.2) = 0) :
    ∃ (η : U) (w : Fin c → ℂ), η ∈ actualRawB x y T U ∧ ∀ ρ : U,
      (T w) (pairD x ρ.val.1 y ρ.val.2) +
        (Q (pairD x ρ.val.1 y ρ.val.2) + (T z) (pairD η.val.1 ρ.val.1 η.val.2 ρ.val.2)) = 0 := by
  let B := actualRawB x y T U
  let ιb : B →ₗ[ℂ] Vel a b := U.subtype.comp B.subtype
  let H : B →ₗ[ℂ] Dual ℂ B := ιb.dualMap.comp ((actual_hessian_operator (T z)).comp ιb)
  let f : Dual ℂ B := -((Q.comp (pairDLinear x y)).comp ιb)
  have hH : H.flip = H := by
    apply LinearMap.ext
    intro η
    apply LinearMap.ext
    intro ρ
    exact actual_hessian_operator_symmetric (T z) (ιb ρ) (ιb η)
  have hf : f ∈ (LinearMap.ker H).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro ρ hρ
    have hJ : ρ.val ∈ actualRawJ x y z T U := by
      apply mem_actualRawJ x y z T U ρ.val ρ.property
      intro τ hτ
      have ha := DFunLike.congr_fun (LinearMap.mem_ker.mp hρ) (⟨τ,hτ⟩ : B)
      exact ha
    change -(Q (pairD x ρ.val.val.1 y ρ.val.val.2)) = 0
    rw [hQ ρ.val hJ,neg_zero]
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℂ ℂ
  let L : ↥B →ₗ[ℂ] ((Fin a ⊕ Fin b) → ℂ) := e.symm.toLinearMap.comp ιb
  have hL : Function.Injective L := e.symm.injective.comp
    (U.subtype_injective.comp B.subtype_injective)
  let hFinite : Module.Finite ℂ ↥B := Module.Finite.of_injective L hL
  let hFree : Module.Free ℂ ↥B := Module.Free.of_divisionRing ℂ ↥B
  let hRef : Module.IsReflexive ℂ ↥B :=
    @Module.IsReflexive.of_finite_of_free ℂ ↥B _ _ _ hFinite hFree
  have hFlip := LinearMap.dualAnnihilator_ker_eq_range_flip (K := ℂ) (V₁ := ↥B) (V₂ := ↥B) (B := H)
  rw [hFlip,hH] at hf
  obtain ⟨η,hη⟩ := hf
  obtain ⟨w,hw⟩ := rawThird_cancel_hessian x y T U (T z) Q η.val (by
    intro ρ hρ
    have h := DFunLike.congr_fun hη (⟨ρ,hρ⟩ : B)
    change (T z) (pairD η.val.val.1 ρ.val.1 η.val.val.2 ρ.val.2) =
      -(Q (pairD x ρ.val.1 y ρ.val.2)) at h
    rw [h,add_neg_cancel])
  exact ⟨η.val,w,η.property,hw⟩

#print axioms actual_local_contact_movement
end RectangularH3.SharedSpine.Literal
