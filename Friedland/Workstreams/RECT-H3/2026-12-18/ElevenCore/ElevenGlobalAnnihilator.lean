import ElevenBlockRestrictions

namespace RectangularH3.ElevenCore

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n r : I → ℕ)
variable {V : I → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

noncomputable def restrictedCovector
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (s t : I) (j : Fin (r s)) : V t →ₗ[ℂ] ℂ where
  toFun v := β s j (Pi.single t v)
  map_add' v w := by
    rw [← map_add]
    congr 1
    funext i
    by_cases h : i = t
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' c v := by
    rw [← map_smul]
    congr 1
    funext i
    by_cases h : i = t
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]

theorem global_map_annihilator_restrict
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (Γ : (BlockAmbient n →ₗ[ℂ] (∀ t, V t)) →ₗ[ℂ] ℂ)
    (h : ∀ G : BlockAmbient n →ₗ[ℂ] (∀ t, V t),
      (∑ s, ∑ j, β s j (G (blockInsert n s
        (pureCoordinates (a s j) (b s j))))) + Γ G = 0)
    (s t : I) (G : Ambient (n s) →ₗ[ℂ] V t) :
    (∑ j, restrictedCovector r β s t j
      (G (pureCoordinates (a s j) (b s j)))) +
      Γ (crossVariation n s t G) = 0 := by
  classical
  have hh := h (crossVariation n s t G)
  have he : (∑ u, ∑ j, β u j
      (crossVariation n s t G (blockInsert n u
        (pureCoordinates (a u j) (b u j))))) =
      ∑ j, restrictedCovector r β s t j
        (G (pureCoordinates (a s j) (b s j))) := by
    rw [Finset.sum_eq_single s]
    · simp [crossVariation_on_source, restrictedCovector]
    · intro u _ hu
      simp [crossVariation_off_source n s t u (Ne.symm hu)]
    · simp
  rw [he] at hh
  exact hh

theorem covector_zero_of_all_restrictions
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (h : ∀ s t j, restrictedCovector r β s t j = 0) :
    ∀ s j, β s j = 0 := by
  classical
  intro s j
  ext v
  have hv : (∑ t, Pi.single t (v t)) = v := by
    funext i
    simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [← hv, map_sum]
  apply Finset.sum_eq_zero
  intro t _
  exact LinearMap.congr_fun (h s t j) (v t)

#print axioms global_map_annihilator_restrict
#print axioms covector_zero_of_all_restrictions

end RectangularH3.ElevenCore
