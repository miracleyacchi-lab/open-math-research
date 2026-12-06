import Mathlib

namespace ResearchVerification.Erdos1052.DistributedPathArithmetic

/-- Exact residual transport across a row, allowing an odd attachment factor. -/
theorem residual_transport (A C R T p q r s m : ℤ)
    (hA : A = C * R) (hp : A * p = T + r)
    (hq : q = m * R * p - 1) (hs : C * q = m * T + s) :
    s = m * r - C := by
  have h : C * q = m * (A * p) - C := by
    rw [hq, hA]
    ring
  rw [hp, hs, mul_add] at h
  linarith

/-- Backward bound, stronger than the previous cofactor bound. -/
theorem backward_residual (r s C A m : ℤ)
    (hm : 2 ≤ m) (hr : 0 < r) (hs : s ≤ C)
    (h : m * r = s + C) (hCA : C ≤ A) : r ≤ C ∧ r ≤ A := by
  have hmr : 2 * r ≤ m * r := mul_le_mul_of_nonneg_right hm (le_of_lt hr)
  constructor
  · linarith
  · linarith

/-- At the triple height, a proper old cofactor gives a proper factor. -/
theorem triple_height_factorization (x C R : ℤ) (h : C * R = x + 1) :
    C * (R * (x ^ 2 - x + 1)) = x ^ 3 + 1 := by
  rw [← mul_assoc, h]
  ring

/-- Exact change of the leaf-minus-root potential for a one-root addition. -/
theorem deficit_increment (L L' R R' leaves consumed : ℤ)
    (hL : L' = L + leaves) (hR : R' + consumed = R + 1) :
    (L' - R') - (L - R) = leaves + consumed - 1 := by
  linarith

end ResearchVerification.Erdos1052.DistributedPathArithmetic

#print axioms ResearchVerification.Erdos1052.DistributedPathArithmetic.residual_transport
#print axioms ResearchVerification.Erdos1052.DistributedPathArithmetic.backward_residual
#print axioms ResearchVerification.Erdos1052.DistributedPathArithmetic.triple_height_factorization
#print axioms ResearchVerification.Erdos1052.DistributedPathArithmetic.deficit_increment
