import Mathlib

/-! Supplementary arithmetic lemmas for the global margins argument.
These are uncompiled candidates, not a formal proof of Friedland's conjecture.
The incidence-matroid, matroid-union, determinant, and dominance steps are
mathematical arguments in THEOREM.md, not assumed as axioms here. -/
namespace FriedlandGlobalMargins

 theorem truncated_density (N D s t k : ℝ)
    (hN : 0 ≤ N) (hs : 0 ≤ s) (hsN : s ≤ N)
    (hk : 0 ≤ k) (hkD : k ≤ D)
    (hdensity : D * s ≤ N * t) :
    k * s ≤ N * min k t := by
  rcases le_total k t with h | h
  · rw [min_eq_left h]
    calc
      k * s ≤ k * N := mul_le_mul_of_nonneg_left hsN hk
      _ = N * k := mul_comm _ _
  · rw [min_eq_right h]
    exact (mul_le_mul_of_nonneg_right hkD hs).trans hdensity

 theorem quotas_cover {ι : Type*} [Fintype ι]
    (N D s t : ℝ) (cap : ι → ℝ)
    (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N)
    (hc : ∀ i, 0 ≤ cap i ∧ cap i ≤ D)
    (hdensity : D * s ≤ N * t)
    (hcap : ∑ i, cap i = N) :
    s ≤ ∑ i, min (cap i) t := by
  classical
  have hsum : (∑ i, cap i * s) ≤ ∑ i, N * min (cap i) t := by
    apply Finset.sum_le_sum
    intro i hi
    exact truncated_density N D s t (le_of_lt hN) hs hsN
      (hc i).1 (hc i).2 hdensity
  rw [← Finset.sum_mul, ← Finset.mul_sum, hcap] at hsum
  by_contra! hbad
  exact (not_lt_of_ge hsum) (mul_lt_mul_of_pos_left hbad hN)

 theorem perfect_family (k : ℤ) :
    (2*k*k)*(2*k+2*k+(4*k-2)-2) = (2*k)*(2*k)*(4*k-2) := by
  ring

 theorem hessian_budget_gap (k : ℝ) (hk : 2 ≤ k) :
    3*(20*k^2-24*k+6) > 34*k^2-32*k+7 := by
  have h₁ : 0 ≤ (k-2)^2 := sq_nonneg _
  nlinarith

 theorem hessian_threshold (k t : ℝ) :
    12*(3*(2*k^2-t)+(t-1)*(8*k-2-3*t)) ≤
      4*(34*k^2-32*k+7) := by
  nlinarith [sq_nonneg (6*t-(8*k-2))]

end FriedlandGlobalMargins
