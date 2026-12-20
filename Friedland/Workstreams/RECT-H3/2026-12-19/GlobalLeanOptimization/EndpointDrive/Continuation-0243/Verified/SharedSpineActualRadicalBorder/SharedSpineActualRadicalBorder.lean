import SharedSpineActualPureRadical
import SharedSpineActualStaticSupportRankReadback
namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix

noncomputable def literalBorderHessian {a b : ℕ} (F : Dual ℂ (Pair a b))
    (U : Submodule ℂ (Vel a b)) : U →ₗ[ℂ] Dual ℂ U :=
  LinearMap.flip
    { toFun := fun u => (hessianForm F u.val).comp U.subtype
      map_add' := by
        intro u v; ext w
        simp only [hessianForm,LinearMap.comp_apply, LinearMap.add_apply,Submodule.coe_add]
        rw [← map_add]
        congr 1
        funext i j
        simp only [pairD, pairDLinear, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
          Prod.snd_add, Pi.add_apply]
        ring
      map_smul' := by
        intro t u; ext w
        simp only [hessianForm,LinearMap.comp_apply,LinearMap.smul_apply,
          RingHom.id_apply,Submodule.coe_smul]
        rw [← map_smul]
        congr 1
        funext i j
        simp only [pairD, pairDLinear, LinearMap.coe_mk, AddHom.coe_mk,
           Pi.smul_apply,smul_eq_mul]
        change w.val.1 i * (t * u.val.2 j) + (t * u.val.1 i) * w.val.2 j =
          t * (w.val.1 i * u.val.2 j + u.val.1 i * w.val.2 j)
        ring }


noncomputable def literalRadicalBorder {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (z : Fin c → ℂ) (N : RawIndex a b c → ℂ)
    (U : Submodule ℂ (Vel a b)) :
    (U × (Fin c → ℂ)) →ₗ[ℂ] (Dual ℂ U × Dual ℂ (Fin c → ℂ)) :=
  let A := U.subtype.dualMap.comp (rawThirdEval x y (rawNormal N))
  let H := literalBorderHessian (rawNormal N z) U
  (((H.comp (LinearMap.fst ℂ U (Fin c → ℂ))) + A.comp (LinearMap.snd ℂ U (Fin c → ℂ))).prod
    (A.flip.comp (LinearMap.fst ℂ U (Fin c → ℂ))))

/-- The only local dimension needed by (4), read from one polynomial
bordered determinant. No basis or classification of the radical. -/
theorem actual_radical_finrank_from_literal_border
    {I : Type} [Fintype I] {a b c : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (U : Submodule ℂ (Vel a b)) (bU : Basis I ℂ U) :
    finrank ℂ (actualRawJ x y z (rawNormal N) U) +
      finrank ℂ (LinearMap.range (literalRadicalBorder x y z N U)) =
        finrank ℂ U + (actual_static_support_restriction N x y (fun j => (bU j).val)).rank := by
  classical
  let A := U.subtype.dualMap.comp (rawThirdEval x y (rawNormal N))
  let H := literalBorderHessian (rawNormal N z) U
  let B := literalRadicalBorder x y z N U
  let J := actualRawJ x y z (rawNormal N) U
  have hH (u v : U) : H u v =
      (hessianForm (rawNormal N z) v.val) u.val := rfl
  have hB (u : U) (v : Fin c → ℂ) : B (u,v) = (H u + A v,A.flip u) := rfl
  have hP : ∀ w ∈ ker B, w.1 ∈ J := by
    rintro ⟨u,v⟩ hw
    have hh := LinearMap.mem_ker.mp hw
    rw [hB] at hh
    have hL : H u + A v = 0 := congrArg Prod.fst hh
    have hR : A.flip u = 0 := congrArg Prod.snd hh
    refine ⟨hR, (Submodule.mem_iInf _).mpr ?_⟩
    intro η
    have hv := DFunLike.congr_fun (LinearMap.mem_ker.mp η.property) v
    change A v η.val = 0 at hv
    have h := DFunLike.congr_fun hL η.val
    change H u η.val + A v η.val = 0 at h
    rw [hv,add_zero,hH] at h
    exact h
  let p : ker B →ₗ[ℂ] J :=
    ((LinearMap.fst ℂ U (Fin c → ℂ)).comp (ker B).subtype).codRestrict J
      (fun w => hP w.val w.property)
  have hsur : Function.Surjective p := by
    intro u
    obtain ⟨v,hv⟩ := (rawThird_cancel_iff x y (rawNormal N) U (H u.val)).mp (by
      intro η hη
      rw [hH]
      exact ((Submodule.mem_iInf _).mp u.property.2 ⟨η,hη⟩))
    have hnull : B (u.val,v) = 0 := by
      rw [hB]
      refine Prod.ext ?_ u.property.1
      apply LinearMap.ext
      intro η
      change H u.val η + A v η = 0
      rw [add_comm]
      exact hv η
    exact ⟨⟨(u.val,v),hnull⟩,Subtype.ext rfl⟩
  let e : ker p ≃ₗ[ℂ] ker A :=
    { toFun := fun w => ⟨w.val.val.2,by
        have hui : w.val.val.1 = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp w.property)
        have hw := LinearMap.mem_ker.mp w.val.property
        have heq : w.val.val = (0,w.val.val.2) := Prod.ext hui rfl
        rw [heq,hB,map_zero,zero_add] at hw
        exact congrArg Prod.fst hw⟩
      invFun := fun v => ⟨⟨(0,v.val),by
          apply LinearMap.mem_ker.mpr
          rw [hB,map_zero,zero_add,map_zero,LinearMap.mem_ker.mp v.property]; rfl⟩,
        LinearMap.mem_ker.mpr (Subtype.ext rfl)⟩
      left_inv := by
        intro w
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val (LinearMap.mem_ker.mp w.property)).symm rfl
      right_inv := by intro v; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hp := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥(ker B)) (V₂:=↥J) p
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,e.finrank_eq] at hp
  have hb := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at hb
  have ha := LinearMap.finrank_range_add_finrank_ker A
  rw [Module.finrank_pi,Fintype.card_fin] at ha
  have hr := actual_static_support_restriction_rank_eq N x y U bU
  change _ = finrank ℂ (range A) at hr
  change finrank ℂ J + finrank ℂ (range B) = _
  omega

#print axioms actual_radical_finrank_from_literal_border
end RectangularH3.SharedSpine.Literal
