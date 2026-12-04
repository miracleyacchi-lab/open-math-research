import Std

namespace Erdos1052.ClusterGrowth

/-- Reciprocal form of the elementary Bernoulli inequality, over the naturals. -/
theorem reciprocal_power (x n : Nat) (hn : n ≤ x) :
    (x + 1)^n * (x - n) ≤ x^(n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : x - n = x - (n+1) + 1 := by omega
    have step : (x+1)*(x-(n+1)) ≤ x*(x-n) := by
      rw [hsub, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    calc
      (x+1)^(n+1)*(x-(n+1)) = (x+1)^n*((x+1)*(x-(n+1))) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (x+1)^n*(x*(x-n)) := Nat.mul_le_mul_left _ step
      _ = x*((x+1)^n*(x-n)) := by ac_rfl
      _ ≤ x*x^(n+1) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = x^((n+1)+1) := by rw [Nat.pow_succ x (n+1), Nat.mul_comm]

/-- A rational tail exceeding one by at least 1/D and consisting of n
factors at most (x+1)/x forces x ≤ n(D+1). -/
theorem tail_cap (x n D : Nat) (hx : 0 < x)
    (tail : (D+1)*x^n ≤ D*(x+1)^n) : x ≤ n*(D+1) := by
  by_cases small : n ≤ x
  · have h : x^n*((D+1)*(x-n)) ≤ x^n*(D*x) := by
      calc
        x^n*((D+1)*(x-n)) = ((D+1)*x^n)*(x-n) := by ac_rfl
        _ ≤ (D*(x+1)^n)*(x-n) := Nat.mul_le_mul_right _ tail
        _ = D*((x+1)^n*(x-n)) := by ac_rfl
        _ ≤ D*x^(n+1) := Nat.mul_le_mul_left _ (reciprocal_power x n small)
        _ = x^n*(D*x) := by rw [Nat.pow_succ]; ac_rfl
    have cancel := Nat.le_of_mul_le_mul_left h (Nat.pow_pos hx)
    have dec : (x-n)+n=x := by omega
    have split : D*x = D*(x-n)+D*n := by rw [← Nat.mul_add, dec]
    rw [split, Nat.add_mul, Nat.one_mul] at cancel
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n D]
    omega
  · have h : n ≤ n*(D+1) := by rw [Nat.mul_succ]; omega
    omega

/-- Iterates the tail-denominator recurrence independent of the prime labels. -/
theorem denom_iteration (D : Nat → Nat) (C : Nat)
    (step : ∀ j, D (j+1) ≤ C * D j ^ 2) (j : Nat) :
    C * D j ≤ (C * D 0)^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      C * D (j+1) ≤ C*(C*D j^2) := Nat.mul_le_mul_left _ (step j)
      _ = (C*D j)*(C*D j) := by rw [Nat.pow_succ]; simp; ac_rfl
      _ ≤ (C*D 0)^(2^j)*(C*D 0)^(2^j) := Nat.mul_le_mul ih ih
      _ = (C*D 0)^(2^(j+1)) := by
        rw [← Nat.pow_add, Nat.pow_succ 2 j]
        congr 1
        omega

#print axioms reciprocal_power
#print axioms tail_cap
#print axioms denom_iteration

end Erdos1052.ClusterGrowth

