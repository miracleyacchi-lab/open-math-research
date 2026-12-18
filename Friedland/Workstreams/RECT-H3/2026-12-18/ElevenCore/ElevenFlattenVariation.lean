import ElevenConcreteFlattenedWitness

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

abbrev FlatVariation (n r : I → ℕ) :=
  (((Fin 8 × (Σ s, Fin (n s))) → ℂ) →ₗ[ℂ] (∀ t, V t)) ×
    ((Σ s, Fin (r s)) → ((Fin 8 → ℂ) × ((Σ s, Fin (n s)) → ℂ)))

noncomputable def flattenVariation (n r : I → ℕ) :
    GlobalVariation (V := V) n r ≃ₗ[ℂ] FlatVariation (V := V) n r where
  toFun d := (d.1.comp (flattenAmbient n).symm.toLinearMap,
    fun j => ((d.2 j.1 j.2).1, flattenColumns n (d.2 j.1 j.2).2))
  invFun d := (d.1.comp (flattenAmbient n).toLinearMap,
    fun s j => ((d.2 ⟨s,j⟩).1, (flattenColumns n).symm (d.2 ⟨s,j⟩).2))
  left_inv d := by
    apply Prod.ext
    · ext v t
      simp
    · funext s j
      simp
  right_inv d := by
    apply Prod.ext
    · ext v t
      simp
    · funext j
      rcases j with ⟨s,j⟩
      simp
  map_add' d e := by
    apply Prod.ext
    · ext v t
      rfl
    · funext j
      simp
  map_smul' c d := by
    apply Prod.ext
    · ext v t
      rfl
    · funext j
      simp

theorem flattened_joint_surjectivity
    (n r : I → ℕ)
    {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    (D : GlobalVariation (V := V) n r →ₗ[ℂ] A)
    (M : GlobalVariation (V := V) n r →ₗ[ℂ] B)
    (h : Function.Surjective (D.prod M)) :
    Function.Surjective
      ((D.comp (flattenVariation n r).symm.toLinearMap).prod
       (M.comp (flattenVariation n r).symm.toLinearMap)) := by
  intro z
  obtain ⟨d,hd⟩ := h z
  exact ⟨flattenVariation n r d, by simpa using hd⟩

#print axioms flattenVariation
#print axioms flattened_joint_surjectivity
end RectangularH3.ElevenCore
