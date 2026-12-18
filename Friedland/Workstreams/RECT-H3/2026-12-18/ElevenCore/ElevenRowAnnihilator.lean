import ElevenJointAnnihilator

namespace RectangularH3.ElevenCore

open scoped BigOperators

theorem joint_unmarked_covector {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (a : Fin r → Fin 8 → ℂ) (b : Fin r → Fin m → ℂ)
    (P : Fin 6 → V →ₗ[ℂ] V)
    (β : Fin r → V →ₗ[ℂ] ℂ)
    (γ : (Fin 6 → (Fin m → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ℂ)
    (h : ∀ G : Ambient m →ₗ[ℂ] V,
      (∑ j, β j (G (pureCoordinates (a j) (b j)))) +
      γ (fun i => (P i).comp (G.comp (rowEmbedding m i))) = 0)
    (u : Fin 8) (hu : 6 ≤ u.val) (w : Fin m) :
    ∑ j, (a j u * b j w) • β j = 0 := by
  ext v
  have hh := h (coordinateVariation u w v)
  have he : (fun i => (P i).comp
      ((coordinateVariation u w v).comp (rowEmbedding m i))) = 0 := by
    funext i
    rw [unmarked_variation_zero u hu w v i]
    ext z
    simp
  rw [he, map_zero, add_zero] at hh
  simpa [coordinateVariation, pureCoordinates, LinearMap.sum_apply,
    LinearMap.smul_apply, map_smul] using hh

/-- A marked row variation is invisible in the row quotient when its
image belongs to the kernel of the chosen projection. -/
theorem marked_variation_zero {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (P : Fin 6 → V →ₗ[ℂ] V) (i : Fin 6) (w : Fin m) (v : V)
    (hv : P i v = 0) :
    (fun k => (P k).comp
      ((coordinateVariation (⟨i.val,by omega⟩ : Fin 8) w v).comp
        (rowEmbedding m k))) = 0 := by
  classical
  funext k
  ext z
  by_cases hk : k = i
  · subst k
    simp [coordinateVariation, rowEmbedding, pureCoordinates, hv]
  · have he : (⟨i.val,by omega⟩ : Fin 8) ≠ ⟨k.val,by omega⟩ := by
      intro h
      apply hk
      apply Fin.ext
      exact (congrArg Fin.val h).symm
    simp [coordinateVariation, rowEmbedding, pureCoordinates, Pi.single_apply, he]

theorem joint_marked_covector {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (a : Fin r → Fin 8 → ℂ) (b : Fin r → Fin m → ℂ)
    (P : Fin 6 → V →ₗ[ℂ] V)
    (β : Fin r → V →ₗ[ℂ] ℂ)
    (γ : (Fin 6 → (Fin m → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ℂ)
    (h : ∀ G : Ambient m →ₗ[ℂ] V,
      (∑ j, β j (G (pureCoordinates (a j) (b j)))) +
      γ (fun i => (P i).comp (G.comp (rowEmbedding m i))) = 0)
    (i : Fin 6) (w : Fin m) (v : V) (hv : P i v = 0) :
    ∑ j, (a j (⟨i.val,by omega⟩ : Fin 8) * b j w) * β j v = 0 := by
  have hh := h (coordinateVariation (⟨i.val,by omega⟩ : Fin 8) w v)
  rw [marked_variation_zero P i w v hv, map_zero, add_zero] at hh
  simpa [coordinateVariation, pureCoordinates, map_smul] using hh

#print axioms joint_unmarked_covector
#print axioms joint_marked_covector

end RectangularH3.ElevenCore
