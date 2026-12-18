import ElevenReserveProductKernel

namespace RectangularH3.ElevenCore

/-- Preserve the row factor when correcting the scalar product by
a core column vector. -/
theorem scalar_product_lift
    {R B S V D : Type*}
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup D] [Module ℂ D]
    (A : (R → B → ℂ) →ₗ[ℂ] V)
    (C : (R → S → ℂ) →ₗ[ℂ] V)
    (psi : (R → S → ℂ) →ₗ[ℂ] D)
    (x : R → ℂ) (y : S → ℂ) (v : B → ℂ)
    (h : A (fun i j => x i * v j) = C (fun i j => x i * y j))
    (hk : psi (fun i j => x i * y j) = 0) :
    ∃ z : B ⊕ S → ℂ,
      (∀ i j, x i * z (Sum.inr j) = x i * y j) ∧
      A (fun i j => x i * z (Sum.inl j)) +
        C (fun i j => x i * z (Sum.inr j)) = 0 ∧
      psi (fun i j => x i * z (Sum.inr j)) = 0 := by
  refine ⟨Sum.elim (-v) y, ?_, ?_, hk⟩
  · intros
    rfl
  · change A (fun i j => x i * (-v j)) + C (fun i j => x i * y j) = 0
    have he : (fun i j => x i * (-v j)) = -(fun i j => x i * v j) := by
      funext i j
      simp
    rw [he,map_neg,h,neg_add_cancel]

/-- Evaluation of a scalar lift with four prescribed core slots. -/
theorem eleven_scalar_lift_identity
    {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V]
    (F : Fin 8 → Y →ₗ[ℂ] V) (G : Fin 3 → Y →ₗ[ℂ] V)
    (A : (Fin 11 → Y) →ₗ[ℂ] V)
    (hA : ∀ z, A z =
      (∑ t : Fin 8, F t (z ⟨t.val, by omega⟩)) +
      (∑ s : Fin 3, G s (z ⟨8 + s.val, by omega⟩)))
    (r : Fin 47 → Fin 3) (x : Fin 47 → Fin 11 → ℂ)
    (v : Fin 47 → Fin 4 → Y) (a : Fin 4 → Fin 8) (c : ℂ)
    (hx_self : ∀ k, x k ⟨8 + (r k).val, by omega⟩ = 1)
    (hx_other : ∀ k s, s ≠ r k → x k ⟨8 + s.val, by omega⟩ = 0)
    (hG : ∀ k i, G (r k) (v k i) = c • F (a i) (v k i))
    (k : Fin 47) :
    A (fun t => x k t • ∑ i : Fin 4, v k i) =
      ∑ i : Fin 4, ((∑ t : Fin 8, x k ⟨t.val, by omega⟩ • F t (v k i)) +
        c • F (a i) (v k i)) := by
  classical
  rw [hA]
  have hs : (∑ s : Fin 3, G s (x k ⟨8 + s.val, by omega⟩ •
      ∑ i : Fin 4, v k i)) = ∑ i : Fin 4, c • F (a i) (v k i) := by
    rw [Finset.sum_eq_single (r k)]
    · simp [hx_self, map_sum, hG]
    · intro s _ hs
      simp [hx_other k s hs]
    · simp
  rw [hs]
  simp only [map_smul, map_sum, Finset.smul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

end RectangularH3.ElevenCore
