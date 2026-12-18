import ElevenGlobalVariationTests

namespace RectangularH3.ElevenCore

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem quotient_marked_cross_invisible
    (n : I → ℕ) (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (s t : I) (u : Fin 8) (w : Fin (n s)) (v : V t)
    (hv : ∀ i : Fin 6, u.val = i.val → v ∈ S t i) :
    globalQuotientMarked n S
      (crossVariation n s t (coordinateVariation u w v)) = 0 := by
  classical
  funext p q i
  ext z
  by_cases hp : p = s
  · subst p
    by_cases hq : q = t
    · subst q
      by_cases hu : u.val = i.val
      · have he : (S t i).mkQ v = 0 :=
          Submodule.Quotient.mk_eq_zero.mpr (hv i hu)
        simp [globalQuotientMarked, crossVariation_on_source,
          coordinateVariation, rowEmbedding, pureCoordinates, map_smul, he]
      · have he : u ≠ (⟨i.val,by omega⟩ : Fin 8) :=
          fun h => hu (congrArg Fin.val h)
        simp [globalQuotientMarked, crossVariation_on_source,
          coordinateVariation, rowEmbedding, pureCoordinates, Pi.single_apply, he]
    · simp [globalQuotientMarked, crossVariation_on_source, Pi.single_eq_of_ne hq]
  · simp [globalQuotientMarked, crossVariation_off_source n s t p (Ne.symm hp)]

theorem actual_row_identity
    (n r : I → ℕ)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (γ : GlobalQuotientMarkedOutput n S →ₗ[ℂ] ℂ)
    (hg : ∀ G : BlockAmbient n →ₗ[ℂ] (∀ t, V t),
      (∑ s, ∑ j, β s j (G (blockInsert n s
        (pureCoordinates (a s j) (b s j))))) +
      γ (globalQuotientMarked n S G) = 0)
    (s t : I) (u : Fin 8) (w : Fin (n s)) (v : V t)
    (hv : ∀ i : Fin 6, u.val = i.val → v ∈ S t i) :
    ∑ j, (a s j u * b s j w) * restrictedCovector r β s t j v = 0 := by
  classical
  let G := coordinateVariation u w v
  have hh := hg (crossVariation n s t G)
  rw [quotient_marked_cross_invisible n S s t u w v hv, map_zero, add_zero] at hh
  rw [Finset.sum_eq_single s] at hh
  · simpa [G, crossVariation_on_source, coordinateVariation,
      pureCoordinates, restrictedCovector, map_smul] using hh
  · intro p _ hp
    simp [crossVariation_off_source n s t p (Ne.symm hp)]
  · simp

#print axioms actual_row_identity

end RectangularH3.ElevenCore
