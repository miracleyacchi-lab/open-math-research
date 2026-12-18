import ElevenFlatFiberApplication

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem flat_incidence_ext
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (D : FlatVariation (V := V) n r →ₗ[ℂ] (∀ s, Fin (r s) → ∀ t, V t))
    (h : ∀ d s j,
      D d s j =
        d.1 (coordinateTensor (Fin 8) (Σ t, Fin (n t))
          (a s j) (flattenColumns n (columnInsert n s (b s j)))) +
        ((globalQuotient n F).comp (flattenAmbient n).symm.toLinearMap)
          (coordinateTensor (Fin 8) (Σ t, Fin (n t))
            (d.2 ⟨s,j⟩).1 (flattenColumns n (columnInsert n s (b s j))) +
           coordinateTensor (Fin 8) (Σ t, Fin (n t))
            (a s j) (d.2 ⟨s,j⟩).2)) :
    D = flatIncidence n r F a b := by
  apply LinearMap.ext
  intro d
  funext s j
  rw [h, flatIncidence_apply]

theorem flat_marked_ext
    (n r : I → ℕ) (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (M : FlatVariation (V := V) n r →ₗ[ℂ] GlobalQuotientMarkedOutput n S)
    (h : ∀ d s t i v, M d s t i v =
      (S t i).mkQ
        (d.1 (flattenAmbient n (blockInsert n s (rowEmbedding (n s) i v))) t)) :
    M = flatMarked n r S := by
  apply LinearMap.ext
  intro d
  funext s t i
  apply LinearMap.ext
  intro v
  rw [h, flatMarked_apply]

theorem flat_joint_of_coordinate_equalities
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (D : FlatVariation (V := V) n r →ₗ[ℂ] (∀ s, Fin (r s) → ∀ t, V t))
    (M : FlatVariation (V := V) n r →ₗ[ℂ] GlobalQuotientMarkedOutput n S)
    (hD : D = flatIncidence n r F a b)
    (hM : M = flatMarked n r S)
    (hs : Function.Surjective (actualJointDifferential n r F a b S)) :
    Function.Surjective (D.prod M) := by
  rw [hD,hM]
  exact flat_joint_surjective n r F a b S hs

end RectangularH3.ElevenCore
