import ElevenGlobalMarked

namespace RectangularH3.ElevenCore

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n : I → ℕ)
variable {V : I → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

noncomputable def markedInsert (s t : I)
    (z : Fin 6 → (Fin (n s) → ℂ) →ₗ[ℂ] V t) :
    MarkedOutput (V := V) n :=
  Pi.single s (Pi.single t z)

theorem globalMarked_cross_insert
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (s t : I) (G : Ambient (n s) →ₗ[ℂ] V t) :
    globalMarked n P (crossVariation n s t G) =
      markedInsert n s t (fun i => (P t i).comp (G.comp (rowEmbedding (n s) i))) := by
  classical
  funext u v i
  by_cases hu : u = s
  · subst u
    by_cases hv : v = t
    · subst v
      simpa [markedInsert] using globalMarked_cross_same n P s t G i
    · rw [globalMarked_cross_other n P s t s v G (Or.inr hv) i]
      simp [markedInsert, Pi.single_eq_of_ne hv]
  · rw [globalMarked_cross_other n P s t u v G (Or.inl hu) i]
    simp [markedInsert, Pi.single_eq_of_ne hu]

noncomputable def restrictedMarkedCovector
    (γ : MarkedOutput (V := V) n →ₗ[ℂ] ℂ) (s t : I) :
    (Fin 6 → (Fin (n s) → ℂ) →ₗ[ℂ] V t) →ₗ[ℂ] ℂ where
  toFun z := γ (markedInsert n s t z)
  map_add' z w := by
    rw [← map_add]
    congr 1
    funext u v i
    by_cases hu : u = s
    · subst u
      by_cases hv : v = t
      · subst v; simp [markedInsert]
      · simp [markedInsert, Pi.single_eq_of_ne hv]
    · simp [markedInsert, Pi.single_eq_of_ne hu]
  map_smul' c z := by
    rw [← map_smul]
    congr 1
    funext u v i
    by_cases hu : u = s
    · subst u
      by_cases hv : v = t
      · subst v; simp [markedInsert]
      · simp [markedInsert, Pi.single_eq_of_ne hv]
    · simp [markedInsert, Pi.single_eq_of_ne hu]

theorem marked_annihilator_cross
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (γ : MarkedOutput (V := V) n →ₗ[ℂ] ℂ)
    (s t : I) (G : Ambient (n s) →ₗ[ℂ] V t) :
    γ (globalMarked n P (crossVariation n s t G)) =
      restrictedMarkedCovector n γ s t
        (fun i => (P t i).comp (G.comp (rowEmbedding (n s) i))) := by
  rw [globalMarked_cross_insert]
  rfl

#print axioms globalMarked_cross_insert
#print axioms marked_annihilator_cross

end RectangularH3.ElevenCore
