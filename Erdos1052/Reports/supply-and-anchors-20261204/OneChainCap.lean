import Std

namespace Erdos1052.OneChainCap

/-- In a chain of odd primes the multiplier is even and no label is 9.
These two necessary conditions suffice for the endpoint cap. -/
inductive Prefix : Nat → Nat → Prop where
  | start : Prefix 3 1
  | step {p M : Nat} (prev : Prefix p M) (m q : Nat)
      (large : 2 ≤ m) (even : m % 2 = 0) (growth : q+1=m*p)
      (noNine : q ≠ 9) : Prefix q (m*M)

theorem endpoint_state {p M : Nat} (hchain : Prefix p M) :
    (p=3 ∧ M=1) ∨ (p=5 ∧ M=2) ∨ 9*M+4 ≤ 4*p := by
  induction hchain with
  | start => decide
  | @step p M prev m q large even growth noNine ih =>
    rcases ih with three | five | strong
    · obtain ⟨rfl,rfl⟩ := three
      by_cases first : m=2
      · right; left
        omega
      · right; right
        simp only [Nat.mul_one]
        omega
    · obtain ⟨rfl,rfl⟩ := five
      right; right
      omega
    · right; right
      have grow :
          9*(m*M)+4*m ≤ 4*(q+1) := calc
        9*(m*M)+4*m = m*(9*M+4) := by
          simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ ≤ m*(4*p) := Nat.mul_le_mul_left m strong
        _ = 4*(q+1) := by rw [growth]; ac_rfl
      omega

theorem endpoint_cap {p M : Nat} (hchain : Prefix p M) : 9*M < 4*p := by
  rcases endpoint_state hchain with first | second | strong <;> omega

/-- The actual odd abundancy is at most the all-singletons value 4M/p.
Clearing the binary factor yields the hypothesis balance. -/
theorem binary_exponent {p M a : Nat} (hchain : Prefix p M) 
    (balance : 2*2^a*p ≤ (2^a+1)*4*M) : a ≤ 2 := by
  by_cases small : a ≤ 2
  · exact small
  · have eight : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ a by omega)
    have h1 := Nat.mul_lt_mul_of_pos_right (endpoint_cap hchain) (Nat.two_pow_pos a)
    have h2 := Nat.mul_le_mul_right M eight
    have scaled : 9*(M*2^a) < 4*(p*2^a) := calc
      9*(M*2^a) = 9*M*2^a := by ac_rfl
      _ < 4*p*2^a := h1
      _ = 4*(p*2^a) := by ac_rfl
    have limit : 2*(p*2^a) ≤ 4*(M*2^a)+4*M := calc
      2*(p*2^a) = 2*2^a*p := by ac_rfl
      _ ≤ (2^a+1)*4*M := balance
      _ = 4*(M*2^a)+4*M := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        ac_rfl
    have low : 8*M ≤ M*2^a := by
      rw [Nat.mul_comm M]
      exact h2
    omega

#print axioms endpoint_state
#print axioms endpoint_cap
#print axioms binary_exponent

end Erdos1052.OneChainCap
