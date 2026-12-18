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

end RectangularH3.ElevenCore
