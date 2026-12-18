import ElevenGlobalMarkedSurjectivity

namespace RectangularH3.ElevenCore

/-- Eliminate a joint annihilator by first eliminating its incidence
component, then using independent surjectivity of the marked component.
No surjectivity of the joint map is assumed. -/
theorem joint_surjective_of_incidence_elimination
    {U A B : Type*}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    (D : U →ₗ[ℂ] A) (M : U →ₗ[ℂ] B)
    (hm : Function.Surjective M)
    (he : ∀ (β : A →ₗ[ℂ] ℂ) (γ : B →ₗ[ℂ] ℂ),
      (∀ u, β (D u) + γ (M u) = 0) → β = 0) :
    Function.Surjective (D.prod M) := by
  apply surjective_of_annihilator_zero
  intro λ hλ
  let β : A →ₗ[ℂ] ℂ := λ.comp (LinearMap.inl ℂ A B)
  let γ : B →ₗ[ℂ] ℂ := λ.comp (LinearMap.inr ℂ A B)
  have hsplit (a : A) (b : B) : λ (a,b) = β a + γ b := by
    change λ (a,b) = λ (a,0) + λ (0,b)
    rw [← map_add]
    simp
  have ha : ∀ u, β (D u) + γ (M u) = 0 := by
    intro u
    rw [← hsplit]
    exact LinearMap.congr_fun hλ u
  have hb := he β γ ha
  have hc : γ = 0 := by
    ext b
    obtain ⟨u,rfl⟩ := hm b
    simpa [hb] using ha u
  ext p
  rcases p with ⟨a,b⟩
  simp [hsplit, hb, hc]

/-- A surjective joint differential realizes every marked direction
while preserving the incidence equations to first order. -/
theorem marked_direction_in_incidence_kernel
    {U A B : Type*}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    (D : U →ₗ[ℂ] A) (M : U →ₗ[ℂ] B)
    (h : Function.Surjective (D.prod M)) :
    Function.Surjective (M.domRestrict D.ker) := by
  intro b
  obtain ⟨u,hu⟩ := h (0,b)
  have hD : D u = 0 := congrArg Prod.fst hu
  have hM : M u = b := congrArg Prod.snd hu
  exact ⟨⟨u, LinearMap.mem_ker.mpr hD⟩, hM⟩

#print axioms joint_surjective_of_incidence_elimination
#print axioms marked_direction_in_incidence_kernel

end RectangularH3.ElevenCore
