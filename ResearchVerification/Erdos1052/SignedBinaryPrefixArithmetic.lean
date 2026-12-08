import Mathlib

namespace ResearchVerification.Erdos1052

/-- Integer cross-products certify the same prefix for a one-sided approximation. -/
theorem signed_binary_prefix_stable (u v d m n : ℤ) (hv : 0 < v) (hd : 0 < d)
    (hl : m * v ≤ u) (hu : u < (m + 1) * v)
    (ha : u * d ≤ n * v) (he : n * v < (u + 1) * d) :
    m * d ≤ n ∧ n < (m + 1) * d := by
  have h₁ : (m * d) * v ≤ n * v := calc
    (m * d) * v = (m * v) * d := by ring
    _ ≤ u * d := mul_le_mul_of_nonneg_right hl hd.le
    _ ≤ n * v := ha
  have hstep : u + 1 ≤ (m + 1) * v := by omega
  have h₂ : n * v < ((m + 1) * d) * v := calc
    n * v < (u + 1) * d := he
    _ ≤ ((m + 1) * v) * d := mul_le_mul_of_nonneg_right hstep hd.le
    _ = ((m + 1) * d) * v := by ring
  constructor
  · by_contra! h
    exact (not_lt_of_ge h₁) (mul_lt_mul_of_pos_right h hv)
  · by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h hv.le)) h₂

#print axioms signed_binary_prefix_stable

end ResearchVerification.Erdos1052
