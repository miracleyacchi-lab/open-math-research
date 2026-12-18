import ElevenMarkedRestriction

namespace RectangularH3.ElevenCore

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n r : I → ℕ)
variable {V : I → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

noncomputable def globalMarkedLinear
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t) :
    (BlockAmbient n →ₗ[ℂ] (∀ t, V t)) →ₗ[ℂ] MarkedOutput (V := V) n where
  toFun := globalMarked n P
  map_add' G H := by
    funext s t i
    ext v
    simp [globalMarked]
  map_smul' c G := by
    funext s t i
    ext v
    simp [globalMarked]

theorem joint_global_restrict
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (γ : MarkedOutput (V := V) n →ₗ[ℂ] ℂ)
    (h : ∀ G : BlockAmbient n →ₗ[ℂ] (∀ t, V t),
      (∑ s, ∑ j, β s j (G (blockInsert n s
        (pureCoordinates (a s j) (b s j))))) +
      γ (globalMarked n P G) = 0)
    (s t : I) (G : Ambient (n s) →ₗ[ℂ] V t) :
    (∑ j, restrictedCovector r β s t j
      (G (pureCoordinates (a s j) (b s j)))) +
      restrictedMarkedCovector n γ s t
        (fun i => (P t i).comp (G.comp (rowEmbedding (n s) i))) = 0 := by
  have hh := global_map_annihilator_restrict n r a b β
    (γ.comp (globalMarkedLinear n P)) h s t G
  change (∑ j, restrictedCovector r β s t j
    (G (pureCoordinates (a s j) (b s j)))) +
    γ (globalMarked n P (crossVariation n s t G)) = 0 at hh
  rw [marked_annihilator_cross] at hh
  exact hh

theorem joint_global_unmarked
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (γ : MarkedOutput (V := V) n →ₗ[ℂ] ℂ)
    (h : ∀ G : BlockAmbient n →ₗ[ℂ] (∀ t, V t),
      (∑ s, ∑ j, β s j (G (blockInsert n s
        (pureCoordinates (a s j) (b s j))))) +
      γ (globalMarked n P G) = 0)
    (s t : I) (u : Fin 8) (hu : 6 ≤ u.val) (w : Fin (n s)) :
    ∑ j, (a s j u * b s j w) • restrictedCovector r β s t j = 0 := by
  exact joint_unmarked_covector (a s) (b s) (P t)
    (restrictedCovector r β s t) (restrictedMarkedCovector n γ s t)
    (joint_global_restrict n r a b P β γ h s t) u hu w

#print axioms joint_global_restrict
#print axioms joint_global_unmarked

end RectangularH3.ElevenCore
