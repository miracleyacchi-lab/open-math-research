import SplitOneActiveBlock

namespace RectangularH3.Contact
variable {K : Type*} [Field K] [Infinite K]

/-- Explicit two-donor square local block for the odd first-gap low
receiver when l=1. No additional owner or diagnostic is used. -/
theorem one_waste_one_active_pool (n : ℕ) (X : ℕ → (SquareAxis n → K))
    (hend : X (n+3) = 0) (hneq : X 1 ≠ X 2)
    (hX : Submodule.span K {x | ∃ i < n+3, X i = x} = ⊤)
    (α : (SquareAxis n → K) →ₗ[K] K)
    (ha : α (fun a => if a = .inl 0 then 1 else 0) = 0) :
    ∃ e : (SquareAxis n → K) ≃ₗ[K] (SquareAxis n → K),
      e (fun a => if a = .inl 0 then 1 else 0) = (fun a => if a = .inl 0 then 1 else 0) ∧
      (∀ x, α (e x) = α x) ∧
      Function.Surjective (fun x : squareGenuine K n × oneActiveRows (K := K) X n =>
        (e (squareTruePrivate n x.1), oneActivePrivate X n x.2,
          e (squareTrueCommon n x.1) + oneActiveCommon X n x.2)) := by
  have hp : Function.Surjective (squareTruePrivate (K := K) n) := by
    intro y
    obtain ⟨u,hu,hy⟩ := (square_true_private_and_diagnostic_excluded (K := K) n).1 y
    exact ⟨⟨u,hu⟩,hy⟩
  obtain ⟨hq,z,hz,hn⟩ := one_active_block_witness (K := K) X n hend hneq hX
  apply pool_two_actual_residuals (squareTruePrivate n) (squareTrueCommon n)
    (oneActivePrivate X n) (oneActiveCommon X n) hp hq _ α ha _ _ z hz hn
  · rw [square_residual_to_common]
    exact squareResidual_hyperplane n
  · rw [square_residual_to_common]
    exact squareResidual_misses n

#print axioms one_waste_one_active_pool
end RectangularH3.Contact
