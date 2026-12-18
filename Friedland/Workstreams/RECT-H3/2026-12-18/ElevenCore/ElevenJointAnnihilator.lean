import ElevenJointDifferential

namespace RectangularH3.ElevenCore

open scoped BigOperators

theorem joint_annihilator_products {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V)
    (a : Fin r → Fin 8 → ℂ) (b : Fin r → Fin m → ℂ)
    (P : Fin 6 → V →ₗ[ℂ] V)
    (β : Fin r → V →ₗ[ℂ] ℂ)
    (γ : (Fin 6 → (Fin m → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ℂ)
    (h : ∀ d : JointVariation m r V,
      (∑ j, β j ((jointDifferential F a b P d).1 j)) +
      γ (jointDifferential F a b P d).2 = 0) :
    ∀ j, (∀ u, β j (F (pureCoordinates u (b j))) = 0) ∧
      (∀ v, β j (F (pureCoordinates (a j) v)) = 0) := by
  classical
  intro j
  apply productDifferential_annihilator F (β j) (a j) (b j)
  ext d
  have hh := h (0, Pi.single j d)
  rw [jointDifferential_pure_product] at hh
  simpa [Pi.single_apply, apply_ite, Finset.sum_ite_eq'] using hh

theorem joint_annihilator_map {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V)
    (a : Fin r → Fin 8 → ℂ) (b : Fin r → Fin m → ℂ)
    (P : Fin 6 → V →ₗ[ℂ] V)
    (β : Fin r → V →ₗ[ℂ] ℂ)
    (γ : (Fin 6 → (Fin m → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ℂ)
    (h : ∀ d : JointVariation m r V,
      (∑ j, β j ((jointDifferential F a b P d).1 j)) +
      γ (jointDifferential F a b P d).2 = 0) :
    ∀ G : Ambient m →ₗ[ℂ] V,
      (∑ j, β j (G (pureCoordinates (a j) (b j)))) +
      γ (fun i => (P i).comp (G.comp (rowEmbedding m i))) = 0 := by
  intro G
  simpa only [jointDifferential_pure_map] using h (G,0)

/-- Rank-one quotient variations supported at an unmarked row do not
change any marked-row output. -/
noncomputable def coordinateVariation {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (u : Fin 8) (w : Fin m) (v : V) : Ambient m →ₗ[ℂ] V where
  toFun z := z (u,w) • v
  map_add' a b := by simp [add_smul]
  map_smul' c a := by simp [smul_smul]

theorem unmarked_variation_zero {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (u : Fin 8) (hu : 6 ≤ u.val) (w : Fin m) (v : V)
    (i : Fin 6) :
    (coordinateVariation u w v).comp (rowEmbedding m i) = 0 := by
  classical
  ext b
  have he : u ≠ (⟨i.val,by omega⟩ : Fin 8) := by
    intro h
    have hh := congrArg Fin.val h
    omega
  simp [coordinateVariation, rowEmbedding, pureCoordinates, Pi.single_apply, he]

#print axioms joint_annihilator_products
#print axioms joint_annihilator_map
#print axioms unmarked_variation_zero

end RectangularH3.ElevenCore
