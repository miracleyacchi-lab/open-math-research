import HigherPrivateCoreFixedProjection1104
import HigherRawRetainedChartGuard1353

namespace RectangularH3.LowDeficit
open LinearMap Module

/-- The quotient projection used by all actual retained owners is the quotient
by the images of the first two *selected* private rows. The triple rank
test supplies an onto restriction, with no second choice of target record. -/
theorem higher_actual_private_quotient1422
    {Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (L R M : Y →ₗ[ℂ] W)
    (hM : Function.Injective M)
    (hFull : Function.Surjective (fun x : Y × Y × Y => L x.1 + R x.2.1 + M x.2.2))
    (P : Y →ₗ[ℂ] (W ⧸ (LinearMap.range L ⊔ LinearMap.range R)))
    (hP : Function.Surjective P) :
    ∃ F : Y →ₗ[ℂ] W, Function.Injective F ∧ LinearMap.range F = LinearMap.range M ∧
      (LinearMap.range L ⊔ LinearMap.range R).mkQ.comp F = P := by
  let S := LinearMap.range L ⊔ LinearMap.range R
  let V := LinearMap.range M
  have hOnto : Function.Surjective (S.mkQ.comp V.subtype) := by
    intro x
    obtain ⟨w, rfl⟩ := S.mkQ_surjective x
    obtain ⟨⟨u,v,t⟩,ht⟩ := hFull w
    refine ⟨⟨M t,LinearMap.mem_range_self M t⟩,?_⟩
    have hl : L u ∈ S := (show LinearMap.range L ≤ S from le_sup_left) (LinearMap.mem_range_self L u)
    have hr : R v ∈ S := (show LinearMap.range R ≤ S from le_sup_right) (LinearMap.mem_range_self R v)
    change S.mkQ (M t) = S.mkQ w
    rw [←ht,map_add,map_add]
    have ha : S.mkQ (L u) = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hl
    have hb : S.mkQ (R v) = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hr
    rw [ha,hb,add_zero,zero_add]
  exact higher_private_core_fixed_projection1104 P S.mkQ V hP hOnto
    (LinearMap.finrank_range_of_inj hM).symm

/-- The same two pair tests ensure that each of the two private horizontal
projections of the third owner is injective on its common P-kernel. Here
we expose the exact subspace intersection used in the existing split
and initial pure-kernel construction. -/
theorem higher_actual_private_third_disjoint1422
    {Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (L M : Y →ₗ[ℂ] W)
    (h : Function.Injective (fun x : Y × Y => L x.1 + M x.2)) :
    Disjoint (LinearMap.range L) (LinearMap.range M) := by
  apply disjoint_iff_inf_le.mpr
  rintro w ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have he : (u,0) = (0,v) := h (by simpa only [map_zero,add_zero,zero_add,hu,hv])
  have hu0 : u = 0 := congrArg Prod.fst he
  simpa only [Submodule.mem_bot,←hu,hu0,map_zero]

#print axioms higher_actual_private_quotient1422
#print axioms higher_actual_private_third_disjoint1422
end RectangularH3.LowDeficit
