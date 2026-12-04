import Std

namespace Erdos1052.AnchorExtension

/-- With binary power x and current odd tip t+1, the sign of the
    abundance change is the sign of x-t. No real logarithms are needed. -/
theorem step_le (x t : Nat) :
    (2*x+2)*(2*t+1) ≤ (2*x+1)*(2*t+2) ↔ t ≤ x := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem step_eq (x t : Nat) :
    (2*x+2)*(2*t+1) = (2*x+1)*(2*t+2) ↔ t = x := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem step_strict (x t : Nat) :
    (2*x+2)*(2*t+1) < (2*x+1)*(2*t+2) ↔ t < x := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

/-- Successive regular extensions double both comparison quantities. -/
theorem preserve_step (x t k : Nat) :
    (2*(2^k*x)+2)*(2*(2^k*t)+1) ≤ (2*(2^k*x)+1)*(2*(2^k*t)+2) ↔ t ≤ x := by
  rw [step_le]
  exact Nat.mul_le_mul_left_iff (Nat.two_pow_pos k)

#print axioms step_le
#print axioms step_eq
#print axioms step_strict
#print axioms preserve_step
end Erdos1052.AnchorExtension
