import Std

/-! Arithmetic used after the structural packet hypotheses have been derived.
Here `q` is the prime index, `1 + 6*k*q` is the distinguished root's
child product, `J` is another root's child product, and `M` is the total
binary direct-child product.  The lemmas use no primality assumption.
-/
namespace Erdos1052.PairedAdic

/-- A second nonleaf contributes at least seven to the product. -/
theorem distinguished_bound (q k M : Nat)
    (budget : 7 * (6*k*q + 1) ≤ M) : 42*k*q < M := by
  calc
    42*k*q = 7 * (6*k*q) := by
      change (7*6)*k*q = _
      ac_rfl
    _ < 7 * (6*k*q + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide)
    _ ≤ M := budget

/-- The full contribution of the distinguished root improves the usual
`36*q*q` numerator by a factor `k`. -/
theorem remaining_charge_bound (q k M J w : Nat)
    (source : 6*q + 1 ≤ 5^w*J)
    (budget : (6*k*q + 1)*J ≤ M) : 36*k*q*q < 5^w*M := by
  calc
    36*k*q*q = (6*q)*(6*k*q) := by
      change (6*6)*k*q*q = _
      ac_rfl
    _ ≤ (6*q + 1)*(6*k*q) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ < (6*q + 1)*(6*k*q + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
    _ ≤ (5^w*J)*(6*k*q + 1) := Nat.mul_le_mul_right _ source
    _ = 5^w*((6*k*q + 1)*J) := by ac_rfl
    _ ≤ 5^w*M := Nat.mul_le_mul_left _ budget

/-- A large absolute lower cutoff together with the quadratic bound gives
a scale-independent linear estimate on the nonexceptional branches. -/
theorem linear_from_squares (s C M : Nat)
    (absBound : C*C < M) (quadBound : s*s < M) : C*s < M := by
  by_cases hs : s ≤ C
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hs) absBound
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right s (by omega)) quadBound

#print axioms distinguished_bound
#print axioms remaining_charge_bound
#print axioms linear_from_squares

end Erdos1052.PairedAdic
