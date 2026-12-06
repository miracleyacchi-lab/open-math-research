import Mathlib

namespace ResearchVerification

/-- Summing the consumed edge capacities. -/
theorem expanded_reserve_consumed_sum {ι : Type*} (s : Finset ι)
    (m : ℤ) (a f : ι → ℤ) :
    (∑ j ∈ s, (m * a j - f j)) =
      m * (∑ j ∈ s, a j) - ∑ j ∈ s, f j := by
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

/-- The row transport budget is equivalent to the residual-flow budget. -/
theorem expanded_reserve_transport_row (m L F : ℤ) :
    F = m * (L - (m - 1)) ↔ m * L - F = m * (m - 1) := by
  rw [mul_sub]
  constructor <;> intro h <;> linarith

/-- The column support budget in consumed-capacity coordinates. -/
theorem expanded_reserve_transport_column (q s p r m F : ℤ) :
    F ≤ r - m - q * s + (q - 1) * p ↔
      (q - 1) * p - F ≥ q * s - r + m := by
  constructor <;> intro h <;> linarith

end ResearchVerification

#print axioms ResearchVerification.expanded_reserve_consumed_sum
#print axioms ResearchVerification.expanded_reserve_transport_row
#print axioms ResearchVerification.expanded_reserve_transport_column
