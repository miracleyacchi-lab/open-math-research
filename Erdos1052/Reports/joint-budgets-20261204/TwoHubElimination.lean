import Std

namespace Erdos1052.TwoHubElimination

/-- Two positive source abundances A/x and B/y have product below 2.
    For weights d and u ≤ d the same product with multiplicities
    (d,u) stays strictly between 1 and 2^d. -/
theorem weightedInterval (A B x y d u : Nat)
    (hy : 0 < y) (hd : 0 < d) (ha : x < A) (hb : y ≤ B)
    (both : A*B < 2*(x*y)) (hu : u ≤ d) :
    x^d*y^u < A^d*B^u ∧ A^d*B^u < 2^d*(x^d*y^u) := by
  have pos_yu : 0 < y^u := Nat.pow_pos hy
  have pos_piece : 0 < y^(d-u) := Nat.pow_pos hy
  constructor
  · have hpow : x^d < A^d := Nat.pow_lt_pow_left ha (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpow pos_yu)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb u))
  · apply (Nat.mul_lt_mul_right pos_piece).mp
    have hs : u+(d-u)=d := by omega
    calc
      A^d*B^u*y^(d-u) ≤ A^d*B^u*B^(d-u) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb (d-u))
      _ = (A*B)^d := by rw [Nat.mul_assoc, ← Nat.pow_add, hs, Nat.mul_pow]
      _ < (2*(x*y))^d := Nat.pow_lt_pow_left both (by omega)
      _ = 2^d*(x^d*y^u)*y^(d-u) := by
        rw [Nat.mul_pow, Nat.mul_pow]
        have hy_split : y^d = y^u * y^(d-u) := (Nat.pow_add y u (d-u)) ▸ (by rw [hs])
        rw [hy_split]
        ac_rfl

#print axioms weightedInterval
end Erdos1052.TwoHubElimination
