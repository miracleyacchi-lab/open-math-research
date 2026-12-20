import SharedSpineContactIdentity

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct

/-- The LIFTS pure-lift step on the same contact roster. It suffices to
put each pure tensor e⊗v with e∈ker T into the span of the actual
z_i⊗J_i. We test this with all annihilating forms on the same C⊗S, not
random rows or an unrelated generic tangent. -/
theorem contact_tensor_ker_contained_of_annihilators {C P S : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup S] [Module ℂ S] {r : ℕ}
    (z : Fin r → C) (J : Fin r → Submodule ℂ S) (T : C →ₗ[ℂ] P)
    (hAnn : ∀ φ : Dual ℂ (C ⊗[ℂ] S),
      (∀ i (v : J i), φ (z i ⊗ₜ[ℂ] (v : S)) = 0) →
      ∀ (e : LinearMap.ker T) (v : S), φ ((e : C) ⊗ₜ[ℂ] v) = 0) :
    LinearMap.range ((LinearMap.ker T).subtype.rTensor S) ≤ LinearMap.range (selectedTerm z J) := by
  classical
  let M := LinearMap.range (selectedTerm z J)
  have hJ : ∀ i (v : J i), z i ⊗ₜ[ℂ] (v : S) ∈ M := by
    intro i v
    refine ⟨Function.update 0 i v,?_⟩
    rw [selectedTerm_apply, Finset.sum_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  have hPure : ∀ (e : LinearMap.ker T) (v : S), (e : C) ⊗ₜ[ℂ] v ∈ M := by
    intro e v
    by_contra h
    obtain ⟨φ,hφ,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have hAnn' : ∀ i (u : J i), φ (z i ⊗ₜ[ℂ] (u : S)) = 0 := by
      intro i u
      have ht : φ (z i ⊗ₜ[ℂ] (u : S)) ∈ M.map φ := Submodule.mem_map_of_mem (hJ i u)
      simpa only [hmap, Submodule.mem_bot] using ht
    exact hφ (hAnn φ hAnn' e v)
  rintro _ ⟨v,rfl⟩
  induction v using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (Submodule.zero_mem M)
  | tmul e v => simpa only [LinearMap.rTensor_tmul, Submodule.subtype_apply] using hPure e v
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem M hu hv

#print axioms contact_tensor_ker_contained_of_annihilators
end RectangularH3.SharedSpine
