import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section

/-- Eliminates the entire target quotient index from each dot product.
Only literal nonzero source-label coefficients need to be replayed. -/
theorem core_reduced_entry157 {K E : Type*} [Semiring K] {R s G : ℕ}
    (A : Matrix E (Fin R × Fin G) K) (J : Matrix (Fin R) (Fin s) K)
    (e : E) (i : Fin s) (d : Fin G) :
    (A * liftKernelColumns151 (Q := G) J : Matrix E (Fin s × Fin G) K) e (i,d) = ∑ l, A e (l,d) * J l i := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,liftKernelColumns151]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

#print axioms core_reduced_entry157
end
end RectangularH3.FortyEight.SmallWide
