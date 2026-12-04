import Mathlib

namespace ResearchVerification.Erdos1052DyadicPadding

/-- One doubling step on a unary integer path. -/
theorem doubling_step (z : ℤ) (j : ℕ) :
    2 * (1 + (2 : ℤ)^j * (z - 1)) - 1 =
      1 + (2 : ℤ)^(j+1) * (z-1) := by
  rw [pow_succ]
  ring

/-- A negative dyadic generator flips precisely the next bit modulo 2^(t+1). -/
theorem minus_bit_flip (t : ℕ) (q : ℤ) :
    (2*q+1)*(1-(2 : ℤ)^t) - (2*q+1) - (2 : ℤ)^t =
      (2 : ℤ)^(t+1)*(-q-1) := by
  rw [pow_succ]
  ring

/-- The root and the minimum number of chains force a strict budget inequality. -/
theorem homogeneous_budget (D C m k : ℕ) (hm : D ≤ m)
    (hb : m*k+1 ≤ D*C) : k < C := by
  by_contra hn
  have hck : C ≤ k := by omega
  have h1 : D*C ≤ m*C := Nat.mul_le_mul_right C hm
  have h2 : m*C ≤ m*k := Nat.mul_le_mul_left m hck
  omega

/-- In the dyadic case, each nontrivial pure branch costs at least four. -/
theorem three_supplier_count (A m : ℕ) (h : 4*m+3 ≤ 4*A) :
    m+1 ≤ A := by
  omega

#print axioms doubling_step
#print axioms minus_bit_flip
#print axioms homogeneous_budget
#print axioms three_supplier_count

end ResearchVerification.Erdos1052DyadicPadding
