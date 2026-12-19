import CoreFanHigherGramQuotient567
import CoreFanRadialQuotientMotionRank563

namespace RectangularH3.FortyEight.SmallWide
open LinearMap
noncomputable section

theorem vertical_quotient_covector581 {V Q : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
    (M : V →ₗ[ℂ] Q) (R : Submodule ℂ V)
    (hM : Function.Surjective M) (hR : ker M=R) :
    ∃ e : Module.Dual ℂ Q ≃ₗ[ℂ] R.dualAnnihilator,
      ∀ l v, (e l).val v=l (M v) := by
  have hRange : range M.dualMap=R.dualAnnihilator := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,hR]
  let F := M.dualMap.codRestrict R.dualAnnihilator
    (fun l => hRange ▸ LinearMap.mem_range_self M.dualMap l)
  have hFi : Function.Injective F := by
    intro a b h
    exact (LinearMap.dualMap_injective_of_surjective hM) (congrArg Subtype.val h)
  have hFs : Function.Surjective F := by
    intro l
    have hl : l.val ∈ range M.dualMap := by rw [hRange]; exact l.property
    obtain ⟨v,hv⟩ := hl
    exact ⟨v,Subtype.ext hv⟩
  exact ⟨LinearEquiv.ofBijective F ⟨hFi,hFs⟩,fun _ _ => rfl⟩

theorem vertical_quotient_flag581 {V Q : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
    (M : V →ₗ[ℂ] Q) (R : Submodule ℂ V)
    (hM : Function.Surjective M) (hR : ker M=R)
    (Z : Submodule ℂ (Module.Dual ℂ V)) :
    let W := R.dualAnnihilator
    let N := Z.comap W.subtype
    ∃ (e : W ≃ₗ[ℂ] Module.Dual ℂ Q)
      (eq : (W ⧸ N) ≃ₗ[ℂ] ((Module.Dual ℂ Q) ⧸ (N.map e.toLinearMap))),
      (∀ z v, e z (M v)=z.val v) ∧
      (∀ z, eq (N.mkQ z)=(N.map e.toLinearMap).mkQ (e z)) := by
  dsimp only
  obtain ⟨f,hf⟩ := vertical_quotient_covector581 M R hM hR
  let W := R.dualAnnihilator
  let N := Z.comap W.subtype
  let e := f.symm
  let eq := Submodule.Quotient.equiv N (N.map e.toLinearMap) e rfl
  refine ⟨e,eq,?_,fun _ => rfl⟩
  intro z v
  exact (hf (e z) v).symm.trans (congrArg (fun y : W => y.val v) (f.apply_symm_apply z))

#print axioms vertical_quotient_flag581
end
end RectangularH3.FortyEight.SmallWide
