import Mathlib

namespace ResearchVerification.Erdos1052.StableSourceCoreArithmetic

/-- Exponential lower estimate used to bound a stabilized source divisor. -/
theorem two_pow_ge_shifted_square (k : ℕ) : (k + 4)^2 ≤ 2^(k + 4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hs : (k + 5)^2 ≤ 2 * (k + 4)^2 := by
      nlinarith [Nat.zero_le (k * k), Nat.zero_le k]
    have hp : 2^(k + 5) = 2^(k + 4) * 2 := by
      rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]
    have h : (k + 5)^2 ≤ 2^(k + 5) := by
      rw [hp]
      omega
    simpa [Nat.succ_eq_add_one, Nat.add_assoc] using h

/-- If the complete ordinary part is bounded by Q and the source hub part by
5*d, then a dyadic-source divisor d cannot escape. The arithmetic hypothesis
comes from the source factorization and elementary LTE, not from H2 itself. -/
theorem binary_core_divisor_cap (d Q : ℕ) (hd : 4 ≤ d)
    (h : 2^d + 1 ≤ 5 * d * Q) : d < 5 * Q := by
  have hEq : d - 4 + 4 = d := by omega
  have hsq := two_pow_ge_shifted_square (d - 4)
  rw [hEq] at hsq
  by_contra hn
  have hle : 5 * Q ≤ d := by omega
  have hm : 5 * d * Q ≤ d ^ 2 := by
    simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_left d hle
  omega

/-- The corresponding source divisor bound when the 2-part is exactly 2. -/
theorem five_core_divisor_cap (d Q : ℕ) (h : 5^d + 1 ≤ 2 * Q) : d < 2 * Q := by
  have hpow : d ≤ 5^d := by
    induction d with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have hp : 0 < 5^k := by positivity
      omega
  omega

#print axioms two_pow_ge_shifted_square
#print axioms binary_core_divisor_cap
#print axioms five_core_divisor_cap

end ResearchVerification.Erdos1052.StableSourceCoreArithmetic
