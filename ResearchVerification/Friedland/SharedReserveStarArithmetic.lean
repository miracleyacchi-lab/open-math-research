import Mathlib

namespace ResearchVerification

/-- A common reserve pool bounds the aggregate dimension assigned to a receiver star. -/
theorem sharedReserveStar_capacity {ι : Type*} (R : Finset ι)
    (m x ell : ℕ) (q H : ι → ℕ)
    (hx : x ≤ ∑ j ∈ R, min ell (q j))
    (hH : ∀ j ∈ R, m * ell ≤ H j) :
    m * x ≤ ∑ j ∈ R, H j := by
  calc
    m * x ≤ m * (∑ j ∈ R, min ell (q j)) := Nat.mul_le_mul_left m hx
    _ = ∑ j ∈ R, m * min ell (q j) := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ R, H j := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Nat.mul_le_mul_left m (min_le_left ell (q j))).trans (hH j hj)

end ResearchVerification

#print axioms ResearchVerification.sharedReserveStar_capacity
