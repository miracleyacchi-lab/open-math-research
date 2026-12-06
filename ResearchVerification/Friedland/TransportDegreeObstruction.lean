import Mathlib

namespace ResearchVerification

/-- The global row budget bounds a uniform upper bound on receiver degrees. -/
theorem transport_degree_budget {ι : Type*} (s : Finset ι)
    (w d : ι → ℤ) (k r b a : ℤ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hd : ∀ j ∈ s, d j ≤ k)
    (hs : ∑ j ∈ s, w j = b * (a - 1) - r)
    (hneed : r - b ≤ ∑ j ∈ s, d j * w j) :
    (k + 1) * r ≤ k * b * (a - 1) + b := by
  have hsum : (∑ j ∈ s, d j * w j) ≤ ∑ j ∈ s, k * w j :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hd j hj) (hw j hj))
  rw [← Finset.mul_sum, hs] at hsum
  have h := hneed.trans hsum
  nlinarith [h]

/-- Weight of an incoming support plus its own group yields a degree cap. -/
theorem transport_support_degree_bound (a c Q d U : ℤ)
    (h₁ : (d + 1) * a - c ≤ U) (h₂ : U ≤ Q) :
    (d + 1) * a ≤ c + Q := by
  linarith

/-- Exact perfect-rank family: its required row budget exceeds degree k. -/
theorem transport_family_degree_contradiction (k p t : ℤ)
    (hk : 2 ≤ k) (hp : 0 < p)
    (h : p * k * t - p ≤ k * (p * ((k + 1) * t - 1) - p * k * t)) : False := by
  have hh : 0 < (k - 1) * p := mul_pos (by linarith) hp
  nlinarith [h, hh]

/-- Threshold excluding degree k+1 or larger in the forward orientation. -/
theorem transport_family_support_gap (k p t : ℤ)
    (h : k * (p - 2) < (2 * (k + 1) - p) * t) :
    k * ((k + 1) * t + p - 2) + p * t < (k + 2) * ((k + 1) * t) := by
  nlinarith [h]

/-- Demand minus the quadratic bound from the total incoming row supply. -/
theorem transport_column_quadratic_gap (a c r m : ℤ) :
    ((a - m) * (c - m) - r + m) - ((c - m) * (c - m - 1)) =
      (c - m) * (a - c + 1) - r + m := by
  ring

end ResearchVerification

#print axioms ResearchVerification.transport_degree_budget
#print axioms ResearchVerification.transport_support_degree_bound
#print axioms ResearchVerification.transport_family_degree_contradiction
#print axioms ResearchVerification.transport_family_support_gap
#print axioms ResearchVerification.transport_column_quadratic_gap
