import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega

namespace RectangularH3.X1

/-- A signed integer score with nonincreasing successive differences lies
above the lower of the two endpoint values. The concavity witness is required
only on the checked finite interval. -/
theorem endpoint_lower_of_discrete_concavity0113 (f : ℕ → ℤ) (n : ℕ)
    (hdiff : ∀ i j, i ≤ j → j < n →
      f (j+1) - f j ≤ f (i+1) - f i) :
    ∀ k, k ≤ n → min (f 0) (f n) ≤ f k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    simp [this]
  | succ n ih =>
    intro k hk
    by_cases he : k = n+1
    · rw [he]; exact min_le_right _ _
    have hn : k ≤ n := by omega
    by_cases hlast : f n ≤ f (n+1)
    · have hfrom : ∀ i, i ≤ n → f 0 ≤ f i := by
        intro i
        induction i with
        | zero => intro _; exact le_rfl
        | succ i hI =>
          intro hi
          have hlocal := hdiff i n (by omega) (Nat.lt_succ_self n)
          have hi0 := hI (by omega)
          omega
      exact (min_le_left _ _).trans (hfrom k hn)
    · have hih := ih (fun i j hij hj => hdiff i j hij (by omega)) k hn
      have ht := min_le_min (le_refl (f 0)) (show f (n+1) ≤ f n by omega)
      exact ht.trans hih

end RectangularH3.X1
#print axioms RectangularH3.X1.endpoint_lower_of_discrete_concavity0113
