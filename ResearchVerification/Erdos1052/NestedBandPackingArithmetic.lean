import Mathlib

namespace ResearchVerification
namespace NestedBandPacking

/-- A point belonging to k sets is covered by one union occurrence and its pairs. -/
theorem multiplicity_pair_bound (k : ℕ) (hk : 1 ≤ k) :
    2 * k ≤ 2 + k * (k - 1) := by
  cases k with
  | zero => omega
  | succ j =>
    simp only [Nat.succ_sub_one]
    cases j with
    | zero => decide
    | succ l =>
      simp only [Nat.succ_eq_add_one]
      have heq : 2 + (l + 1 + 1) * (l + 1) =
          2 * (l + 1 + 1) + l * (l + 1) := by ring
      rw [heq]
      omega

/-- Scalar contradiction once a total budget is smaller than the required sum. -/
theorem packing_contradiction (required actual budget : ℚ)
    (hlo : required ≤ actual) (hhi : actual ≤ budget)
    (hgap : budget < required) : False := by
  linarith

end NestedBandPacking
end ResearchVerification

#print axioms ResearchVerification.NestedBandPacking.multiplicity_pair_bound
#print axioms ResearchVerification.NestedBandPacking.packing_contradiction
