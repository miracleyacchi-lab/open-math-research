import X1DiscreteConcavity0113

namespace RectangularH3.X1

/-- The witnessed one-step inequalities from subspace exchange imply the
pairwise successive-difference order used by the endpoint consumer. -/
theorem antitone_difference_of_exchange0113 (f : ℕ → ℤ) (n : ℕ)
    (hstep : ∀ k, k+1 < n → f (k+2) - f (k+1) ≤ f (k+1) - f k) :
    ∀ i j, i ≤ j → j < n →
      f (j+1) - f j ≤ f (i+1) - f i := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step j _ ih =>
    intro h
    exact (hstep j h).trans (ih (by omega))

end RectangularH3.X1
#print axioms RectangularH3.X1.antitone_difference_of_exchange0113
