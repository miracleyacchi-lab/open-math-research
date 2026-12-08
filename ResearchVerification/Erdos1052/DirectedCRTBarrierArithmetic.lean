import Mathlib

namespace ResearchVerification

/-- A positive bounded step cannot wrap past the consecutive forbidden interval. -/
theorem directedCRTBarrier_step (M D x y c : ℤ)
    (hxM : x < M) (hyD : D ≤ y)
    (hc1 : 1 ≤ c) (hcD : c ≤ D)
    (h : y = x + c ∨ y = x + c - M) : x + 1 ≤ y := by
  rcases h with h | h <;> omega

/-- An integer trajectory increasing by at least one has bounded length in an interval. -/
theorem directedCRTBarrier_length (x : ℕ → ℤ) (M D : ℤ) (n : ℕ)
    (hlo : D ≤ x 0) (hhi : x n < M)
    (hstep : ∀ i < n, x i + 1 ≤ x (i + 1)) :
    (n : ℤ) + 1 ≤ M - D := by
  have hg : ∀ k ≤ n, x 0 + (k : ℤ) ≤ x k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have ha := ih (by omega)
      have hb := hstep k (by omega)
      rw [Nat.cast_succ]
      omega
  have hn := hg n (le_refl n)
  omega

end ResearchVerification
