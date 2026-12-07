import Mathlib

namespace ResearchVerification

/-- A nonzero rational gap cannot be smaller than its integer cross-product. -/
theorem markedDerivative_scaled_gap (A Q U V M : ℕ)
    (hpos : U * Q < A * V)
    (hgap : (A * V - U * Q) * M ≤ U * Q) : M ≤ U * Q := by
  have hp : 1 ≤ A * V - U * Q := by omega
  calc
    M = 1 * M := by simp
    _ ≤ (A * V - U * Q) * M := Nat.mul_le_mul_right M hp
    _ ≤ U * Q := hgap

/-- Cancel a positive integer scale, without division. -/
theorem markedDerivative_cancel_scale (s m n : ℕ)
    (hs : 0 < s) (h : s * m ≤ s * n) : m ≤ n := by
  by_contra hn
  have hm : n + 1 ≤ m := by omega
  have hh : s * (n + 1) ≤ s * m := Nat.mul_le_mul_left s hm
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

/-- Source-scale separation when the denominator omits a marked path charge. -/
theorem markedDerivative_dyadic_budget (A Q U V h m y w : ℕ)
    (hlt : U * Q < A * V)
    (hgap : (A * V - U * Q) * 2 ^ (h + (m + y)) ≤ U * Q)
    (hden : Q ≤ 2 ^ h * 5 ^ w) : 2 ^ (m + y) ≤ U * 5 ^ w := by
  have hp := markedDerivative_scaled_gap A Q U V (2 ^ (h + (m + y))) hlt hgap
  have hh : 2 ^ h * 2 ^ (m + y) ≤ 2 ^ h * (U * 5 ^ w) := by
    calc
      _ = 2 ^ (h + (m + y)) := (pow_add (2 : ℕ) h (m + y)).symm
      _ ≤ U * Q := hp
      _ ≤ U * (2 ^ h * 5 ^ w) := Nat.mul_le_mul_left U hden
      _ = _ := by ac_rfl
  exact markedDerivative_cancel_scale _ _ _ (by positivity) hh

/-- Numerator recurrence for the uniform five-derivative tail. -/
theorem markedDerivative_five_tail (m : ℕ) :
    2 * (m ^ 3 + 8 * m ^ 2 + 27 * m + 40) =
      ((m + 1) ^ 3 + 8 * (m + 1) ^ 2 + 27 * (m + 1) + 40) +
        (m + 2) ^ 2 * (m + 1) := by ring

/-- Numerator recurrence for the uniform binary-derivative tail. -/
theorem markedDerivative_binary_tail (m : ℕ) :
    2 * (2 * m ^ 3 + 25 * m ^ 2 + 108 * m + 179) =
      (2 * (m + 1) ^ 3 + 25 * (m + 1) ^ 2 + 108 * (m + 1) + 179) +
        (m + 2) ^ 2 * (2 * m + 11) := by ring

#print axioms markedDerivative_scaled_gap
#print axioms markedDerivative_cancel_scale
#print axioms markedDerivative_dyadic_budget
#print axioms markedDerivative_five_tail
#print axioms markedDerivative_binary_tail

end ResearchVerification
