import Mathlib

namespace ResearchVerification

/-- Fractional two-cross receiver budget: the deficit of disjoint allocations
can be repaired by disjoint pairs of donors, each sharing one receiver. -/
theorem sharedCrossPairBudget (k m t : ℤ) (hk : 0 ≤ k)
    (h : k * (2 * m - 1) ≤ 2 * t) :
    2 * max 0 (k * m - t) ≤ k ∧
      k * m - max 0 (k * m - t) ≤ t := by
  have h' : 2 * (k * m - t) ≤ k := by nlinarith
  by_cases hp : 0 ≤ k * m - t
  · rw [max_eq_right hp]
    constructor
    · exact h'
    · linarith
  · rw [max_eq_left (le_of_not_ge hp)]
    constructor
    · simpa using hk
    · linarith

/-- At the two-cross boundary, the usual expected-rank dimension budget
implies the matched remainder budget. -/
theorem sharedCrossBoundaryBudget (n t S d : ℤ)
    (hd : d = S - 2) (h : n * d ≤ t * S) :
    (n - t) * d ≤ 2 * t := by
  rw [hd] at h ⊢
  nlinarith

end ResearchVerification
