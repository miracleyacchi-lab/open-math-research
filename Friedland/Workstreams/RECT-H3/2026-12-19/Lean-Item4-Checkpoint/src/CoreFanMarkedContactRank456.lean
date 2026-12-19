import Mathlib.Data.Complex.Basic
import CoreFanTensorUpper403

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct
noncomputable section
variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [Module ℂ P]
  [AddCommGroup S] [Module ℂ S]

def markedContactSum456 (z : I → P) (B : I → Submodule ℂ S) :
    ((i : I) → B i) →ₗ[ℂ] (P ⊗[ℂ] S) where
  toFun u := ∑ i, z i ⊗ₜ[ℂ] (u i : S)
  map_add' u v := by simp [TensorProduct.tmul_add,Finset.sum_add_distrib]
  map_smul' k u := by simp [TensorProduct.tmul_smul,Finset.smul_sum]

theorem range_markedContactSum456 (z : I → P) (B : I → Submodule ℂ S) :
    range (markedContactSum456 z B) =
      labelledContactTensor403 (fun i => Submodule.span ℂ {z i}) B := by
  classical
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    apply Submodule.sum_mem
    intro i _
    exact Submodule.subset_span ⟨i,⟨z i,Submodule.subset_span (Set.mem_singleton _)⟩,u i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,x,y,rfl⟩
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp x.property
    let u : (j : I) → B j := Pi.single i (k • y)
    refine ⟨u,?_⟩
    change (∑ j, z j ⊗ₜ[ℂ] (u j : S)) =
      (x : P) ⊗ₜ[ℂ] (y : S)
    rw [Finset.sum_eq_single i]
    · simp [u,← hk,TensorProduct.smul_tmul,TensorProduct.tmul_smul]
    · intro j _ hj
      simp [u,Pi.single_eq_of_ne hj]
    · simp

theorem marked_contact_rank_nullity456 [FiniteDimensional ℂ S]
    (z : I → P) (B : I → Submodule ℂ S) :
    finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {z i}) B) +
      finrank ℂ (ker (markedContactSum456 z B)) = ∑ i, finrank ℂ (B i) := by
  rw [← range_markedContactSum456,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi_fintype]

theorem marked_contact_change_axis456 {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (e : P ≃ₗ[ℂ] Q) (z : I → P) (B : I → Submodule ℂ S) :
    ker (markedContactSum456 (e ∘ z) B) = ker (markedContactSum456 z B) := by
  let F := TensorProduct.map e.toLinearMap (LinearMap.id : S →ₗ[ℂ] S)
  let G := TensorProduct.map e.symm.toLinearMap (LinearMap.id : S →ₗ[ℂ] S)
  have hGF : G.comp F=LinearMap.id := by
    apply TensorProduct.ext'
    intro p s
    simp [G,F]
  have hi : Function.Injective F :=
    Function.LeftInverse.injective (fun x => LinearMap.congr_fun hGF x)
  have hF (u : (i : I) → B i) :
      markedContactSum456 (e ∘ z) B u = F (markedContactSum456 z B u) := by
    simp [markedContactSum456,F]
  apply Submodule.ext
  intro u
  rw [LinearMap.mem_ker,LinearMap.mem_ker,hF]
  exact ⟨fun h => hi (h.trans F.map_zero.symm),fun h => by rw [h,map_zero]⟩

omit [Fintype I] in
theorem marked_contact_annihilator456 (z : I → P) (B : I → Submodule ℂ S)
    (f : P →ₗ[ℂ] Module.Dual ℂ S) :
    (labelledContactTensor403 (fun i => Submodule.span ℂ {z i}) B).map
      (TensorProduct.lift f) = ⊥ ↔
      ∀ i (y : B i), f (z i) y.val=0 := by
  rw [labelled_contact_annihilator403]
  constructor
  · intro h i y
    exact h i ⟨z i,Submodule.subset_span (Set.mem_singleton _)⟩ y
  · intro h i x y
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp x.property
    change f x.val y.val=0
    rw [← hk,map_smul,LinearMap.smul_apply,h i y,smul_zero]

theorem marked_contact_embed_second456 {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : S →ₗ[ℂ] W) (he : Function.Injective e) (z : I → P) (B : I → Submodule ℂ S) :
    ker ((TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) e).comp (markedContactSum456 z B)) =
      ker (markedContactSum456 z B) := by
  let F := TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) e
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let G := TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) g
  have hGF : G.comp F=LinearMap.id := by
    apply TensorProduct.ext'
    intro p s
    have h : g (e s)=s := LinearMap.congr_fun hg s
    simp [G,F,h]
  have hi : Function.Injective F :=
    Function.LeftInverse.injective (fun x => LinearMap.congr_fun hGF x)
  apply Submodule.ext
  intro u
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply]
  exact ⟨fun h => hi (h.trans F.map_zero.symm),fun h => by rw [h,map_zero]⟩

#print axioms marked_contact_rank_nullity456
end
end RectangularH3.FortyEight.SmallWide
