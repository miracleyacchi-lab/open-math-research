import HigherActualPrivateQuotient1422

namespace RectangularH3.LowDeficit
open LinearMap

/-- The selected retained record itself supplies the common P₀: take the
real third horizontal map followed by the quotient by the first two. No
independent quotient or chosen projection on another record is needed. -/
theorem higher_fixed_p_from_selected_record1422
    {H Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (L R : Y →ₗ[ℂ] W) (M : H → Y →ₗ[ℂ] W) (third : H)
    (hInj : ∀ i, Function.Injective (M i))
    (hFull : ∀ i, Function.Surjective (fun x : Y × Y × Y => L x.1 + R x.2.1 + M i x.2.2))
    (hL3 : Function.Injective (fun x : Y × Y => L x.1 + M third x.2))
    (hR3 : Function.Injective (fun x : Y × Y => R x.1 + M third x.2)) :
    let S := LinearMap.range L ⊔ LinearMap.range R
    let P := S.mkQ.comp (M third)
    Function.Surjective P ∧
    Disjoint (LinearMap.range L) (LinearMap.range (M third)) ∧
    Disjoint (LinearMap.range R) (LinearMap.range (M third)) ∧
    ∃ F : H → Y →ₗ[ℂ] W,
      (∀ i, Function.Injective (F i)) ∧
      (∀ i, LinearMap.range (F i) = LinearMap.range (M i)) ∧
      (∀ i, S.mkQ.comp (F i) = P) := by
  dsimp only
  let S := LinearMap.range L ⊔ LinearMap.range R
  let P := S.mkQ.comp (M third)
  have hP : Function.Surjective P := by
    intro x
    obtain ⟨w,rfl⟩ := S.mkQ_surjective x
    obtain ⟨⟨u,v,t⟩,hw⟩ := hFull third w
    refine ⟨t,?_⟩
    have hl : L u ∈ S := (show LinearMap.range L ≤ S from le_sup_left) (LinearMap.mem_range_self L u)
    have hr : R v ∈ S := (show LinearMap.range R ≤ S from le_sup_right) (LinearMap.mem_range_self R v)
    change S.mkQ (M third t) = S.mkQ w
    rw [←hw,map_add,map_add]
    have ha : S.mkQ (L u) = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hl
    have hb : S.mkQ (R v) = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hr
    rw [ha,hb,add_zero,zero_add]
  choose F hF using fun i =>
    higher_actual_private_quotient1422 L R (M i) (hInj i) (hFull i) P hP
  exact ⟨hP,higher_actual_private_third_disjoint1422 L (M third) hL3,
    higher_actual_private_third_disjoint1422 R (M third) hR3,
    F,fun i => (hF i).1,fun i => (hF i).2.1,fun i => (hF i).2.2⟩

#print axioms higher_fixed_p_from_selected_record1422
end RectangularH3.LowDeficit
