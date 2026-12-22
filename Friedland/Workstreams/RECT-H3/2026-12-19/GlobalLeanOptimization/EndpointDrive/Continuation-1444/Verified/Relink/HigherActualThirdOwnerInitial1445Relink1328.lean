import HigherActualPrivateSplit1422
import HigherActualInitialCoreLabels1226Relink1328

namespace RectangularH3.LowDeficit
open LinearMap

/-- For the literal third owner, the original pair-rank intersections
give both exact ker P₀ injections after the already verified physical
decomposition. The quotient coordinate is the original P₀ itself. -/
theorem higher_actual_third_owner_initial1445
    {Y W : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (L R M : Y →ₗ[ℂ] W)
    (hLR : Function.Injective (fun x : Y × Y => L x.1 + R x.2))
    (hLM : Function.Injective (fun x : Y × Y => L x.1 + M x.2))
    (hRM : Function.Injective (fun x : Y × Y => R x.1 + M x.2)) :
    let S := LinearMap.range L ⊔ LinearMap.range R
    let P := S.mkQ.comp M
    ∃ e : ((Y × Y) × (W ⧸ S)) ≃ₗ[ℂ] W,
      (∀ u : Y, e ((u,0),0) = L u) ∧
      (∀ u : Y, e ((0,u),0) = R u) ∧
      ∀ H : Y →ₗ[ℂ] ((Y × Y) × (W ⧸ S)),
        H = e.symm.toLinearMap.comp M →
        (∀ y, (H y).2 = P y) ∧
        Function.Injective (fun y : LinearMap.ker P => (H y.val).1.1) ∧
        Function.Injective (fun y : LinearMap.ker P => (H y.val).1.2) := by
  dsimp only
  let S := LinearMap.range L ⊔ LinearMap.range R
  let P := S.mkQ.comp M
  obtain ⟨e,hl,hr,hq⟩ := higher_actual_private_split1422 L R hLR
  refine ⟨e,hl,hr,?_⟩
  intro H hH
  have hread (y : Y) : e (H y) = M y := by
    rw [hH]
    exact e.apply_symm_apply _
  have hp (y : Y) : (H y).2 = P y := by
    rw [← hq (H y),hread]
    rfl
  have hzero (y z : LinearMap.ker P) : (H y.val).2 = (H z.val).2 := by
    rw [hp,hp,show P y.val = 0 from y.property,show P z.val = 0 from z.property]
  refine ⟨hp, ?_, ?_⟩
  · intro y z h
    have he : H y.val - H z.val = ((0,(H y.val).1.2 - (H z.val).1.2),0) :=
      Prod.ext (Prod.ext (sub_eq_zero.mpr h) rfl) (sub_eq_zero.mpr (hzero y z))
    have hm : M y.val - M z.val = R ((H y.val).1.2 - (H z.val).1.2) := by
      rw [← hread y.val,← hread z.val,← map_sub,he,hr]
    have hEq : M (y.val-z.val) = R ((H y.val).1.2 - (H z.val).1.2) := by rw [map_sub,hm]
    have hpair : ((H y.val).1.2 - (H z.val).1.2,0) = (0,y.val-z.val) :=
      hRM (by simp only [map_zero,add_zero,zero_add,hEq])
    exact Subtype.ext (sub_eq_zero.mp ((congrArg Prod.snd hpair).symm))
  · intro y z h
    have he : H y.val - H z.val = (((H y.val).1.1 - (H z.val).1.1,0),0) :=
      Prod.ext (Prod.ext rfl (sub_eq_zero.mpr h)) (sub_eq_zero.mpr (hzero y z))
    have hm : M y.val - M z.val = L ((H y.val).1.1 - (H z.val).1.1) := by
      rw [← hread y.val,← hread z.val,← map_sub,he,hl]
    have hEq : M (y.val-z.val) = L ((H y.val).1.1 - (H z.val).1.1) := by rw [map_sub,hm]
    have hpair : ((H y.val).1.1 - (H z.val).1.1,0) = (0,y.val-z.val) :=
      hLM (by simp only [map_zero,add_zero,zero_add,hEq])
    exact Subtype.ext (sub_eq_zero.mp ((congrArg Prod.snd hpair).symm))

#print axioms higher_actual_third_owner_initial1445
end RectangularH3.LowDeficit
