import ElevenGlobalDifferential

namespace RectangularH3.ElevenCore

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (n r : I → ℕ)
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem actual_annihilator_variations
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (γ : GlobalQuotientMarkedOutput n S →ₗ[ℂ] ℂ)
    (ha : ∀ d : GlobalVariation (V := V) n r,
      (∑ s, ∑ j, β s j (globalIncidenceDifferential n r F a b d s j)) +
      γ (globalMarkedDifferential n r S d) = 0) :
    (∀ s t j v, restrictedCovector r β s t j
      (F t (pureCoordinates (a s j) v)) = 0) ∧
    (∀ s j u, restrictedCovector r β s s j
      (F s (pureCoordinates u (b s j))) = 0) := by
  classical
  constructor
  · intro s t j v
    let d : GlobalVariation (V := V) n r :=
      (0, Pi.single s (Pi.single j (0, Pi.single t v)))
    have hh := ha d
    simpa [d, globalIncidenceDifferential, globalMarkedDifferential,
      globalQuotientMarked, globalQuotient, blockInsert, pureCoordinates,
      restrictedCovector, Pi.single_apply, apply_ite, Finset.sum_ite_eq'] using hh
  · intro s j u
    let d : GlobalVariation (V := V) n r :=
      (0, Pi.single s (Pi.single j (u,0)))
    have hh := ha d
    simpa [d, globalIncidenceDifferential, globalMarkedDifferential,
      globalQuotientMarked, globalQuotient, blockInsert, pureCoordinates,
      restrictedCovector, Pi.single_apply, apply_ite, Finset.sum_ite_eq'] using hh

theorem actual_annihilator_map
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ)
    (γ : GlobalQuotientMarkedOutput n S →ₗ[ℂ] ℂ)
    (ha : ∀ d : GlobalVariation (V := V) n r,
      (∑ s, ∑ j, β s j (globalIncidenceDifferential n r F a b d s j)) +
      γ (globalMarkedDifferential n r S d) = 0) :
    ∀ G : BlockAmbient n →ₗ[ℂ] (∀ t, V t),
      (∑ s, ∑ j, β s j (G (blockInsert n s
        (pureCoordinates (a s j) (b s j))))) +
      γ (globalQuotientMarked n S G) = 0 := by
  intro G
  simpa [globalIncidenceDifferential, globalMarkedDifferential,
    globalQuotient, blockInsert, pureCoordinates] using ha (G,0)

#print axioms actual_annihilator_variations
#print axioms actual_annihilator_map

end RectangularH3.ElevenCore
