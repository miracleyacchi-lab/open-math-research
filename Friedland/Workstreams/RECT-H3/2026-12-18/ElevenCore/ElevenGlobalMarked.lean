import ElevenGlobalAnnihilator

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n : I → ℕ)
variable {V : I → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

abbrev MarkedOutput := ∀ s t : I, Fin 6 → (Fin (n s) → ℂ) →ₗ[ℂ] V t

noncomputable def globalMarked
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (G : BlockAmbient n →ₗ[ℂ] (∀ t, V t)) : MarkedOutput n :=
  fun s t i =>
    (P t i).comp
      ((LinearMap.proj t).comp
        (G.comp ((blockInsert n s).comp (rowEmbedding (n s) i))))

theorem globalMarked_cross_same
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (s t : I) (G : Ambient (n s) →ₗ[ℂ] V t) (i : Fin 6) :
    globalMarked n P (crossVariation n s t G) s t i =
      (P t i).comp (G.comp (rowEmbedding (n s) i)) := by
  ext v
  simp [globalMarked, crossVariation_on_source]

theorem globalMarked_cross_other
    (P : ∀ t, Fin 6 → V t →ₗ[ℂ] V t)
    (s t u v : I) (G : Ambient (n s) →ₗ[ℂ] V t)
    (hne : u ≠ s ∨ v ≠ t) (i : Fin 6) :
    globalMarked n P (crossVariation n s t G) u v i = 0 := by
  ext w
  rcases hne with hu | hv
  · simp [globalMarked, crossVariation_off_source n s t u (Ne.symm hu)]
  · by_cases hu : u = s
    · subst u
      simp [globalMarked, crossVariation_on_source, Pi.single_eq_of_ne hv]
    · simp [globalMarked, crossVariation_off_source n s t u (Ne.symm hu)]

/-- Use a genuine quotient target rather than an arbitrary endomorphism
codomain when representing Grassmann tangent directions. -/
noncomputable def markedQuotient {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ W) : W →ₗ[ℂ] (W ⧸ S) := S.mkQ

theorem markedQuotient_kernel {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ W) (w : W) :
    markedQuotient S w = 0 ↔ w ∈ S := by
  exact Submodule.Quotient.mk_eq_zero

#print axioms globalMarked_cross_same
#print axioms globalMarked_cross_other
#print axioms markedQuotient_kernel

end RectangularH3.ElevenCore
