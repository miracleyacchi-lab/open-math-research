import ElevenMarkedSurjectivity

namespace RectangularH3.ElevenCore

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n : I → ℕ)
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

abbrev GlobalQuotientMarkedOutput (S : ∀ t, Fin 6 → Submodule ℂ (V t)) :=
  ∀ s t : I, ∀ i : Fin 6, (Fin (n s) → ℂ) →ₗ[ℂ] (V t ⧸ S t i)

noncomputable def globalQuotientMarked
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (G : BlockAmbient n →ₗ[ℂ] (∀ t, V t)) :
    GlobalQuotientMarkedOutput n S :=
  fun s t i => (S t i).mkQ.comp ((LinearMap.proj t).comp
    (G.comp ((blockInsert n s).comp (rowEmbedding (n s) i))))

theorem globalQuotientMarked_surjective
    (S : ∀ t, Fin 6 → Submodule ℂ (V t)) :
    Function.Surjective (globalQuotientMarked n S) := by
  classical
  intro f
  choose g hg using fun s t =>
    quotientMarkedMap_surjective (m := n s) (S t) (f s t)
  let G : BlockAmbient n →ₗ[ℂ] (∀ t, V t) :=
    ∑ s, ∑ t, crossVariation n s t (g s t)
  refine ⟨G, ?_⟩
  funext s t i
  ext v
  have he : G (blockInsert n s (rowEmbedding (n s) i v)) t =
      g s t (rowEmbedding (n s) i v) := by
    simp only [G, LinearMap.sum_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single s]
    · simp [crossVariation_on_source, Pi.single_apply, Finset.sum_ite_eq']
    · intro u _ hu
      simp [crossVariation_off_source n u _ s hu]
    · simp
  change (S t i).mkQ (G (blockInsert n s (rowEmbedding (n s) i v)) t) = f s t i v
  rw [he]
  exact LinearMap.congr_fun (congrFun (hg s t) i) v

theorem globalQuotientMarked_annihilator_zero
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (γ : GlobalQuotientMarkedOutput n S →ₗ[ℂ] ℂ)
    (hγ : ∀ G, γ (globalQuotientMarked n S G) = 0) : γ = 0 := by
  ext f
  obtain ⟨G,rfl⟩ := globalQuotientMarked_surjective n S f
  exact hγ G

#print axioms globalQuotientMarked_surjective
#print axioms globalQuotientMarked_annihilator_zero

end RectangularH3.ElevenCore
