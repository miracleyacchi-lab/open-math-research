import Std

namespace Erdos1052.ScalarRootCaps

/-- Two separate size tests, with all abundance fractions cross-multiplied.
    The direct five supply of the binary source and the direct two supply
    of the five source are both one. -/
theorem twoSourceCaps
    (H2 H5 W2 W5 R2 R5 A2 B2 A5 B5 : Nat)
    (cancel2 : R2 * A2 = 2 ^ H2 * 5 ^ W2 * B2)
    (cancel5 : R5 * A5 = 2 ^ H5 * 5 ^ W5 * B5)
    (upper : 5 ^ (W2 + 1) * B2 < 2 ^ H5 * A2)
    (lower : 2 * 2 ^ H5 * B5 < 5 ^ (W2 + 1) * A5) :
    5 * R2 < 2 ^ (H2 + H5) ∧ 2 * R5 < 5 ^ (W5 + (W2 + 1)) := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := A2)
    calc
      5 * R2 * A2 = 5 * (R2 * A2) := Nat.mul_assoc ..
      _ = 2 ^ H2 * (5 ^ (W2 + 1) * B2) := by
        rw [cancel2, Nat.pow_succ]
        ac_rfl
      _ < 2 ^ H2 * (2 ^ H5 * A2) :=
        Nat.mul_lt_mul_of_pos_left upper (Nat.pow_pos (by decide))
      _ = 2 ^ (H2 + H5) * A2 := by rw [Nat.pow_add, Nat.mul_assoc]
  · apply Nat.lt_of_mul_lt_mul_right (a := A5)
    calc
      2 * R5 * A5 = 2 * (R5 * A5) := Nat.mul_assoc ..
      _ = 5 ^ W5 * (2 * 2 ^ H5 * B5) := by rw [cancel5]; ac_rfl
      _ < 5 ^ W5 * (5 ^ (W2 + 1) * A5) :=
        Nat.mul_lt_mul_of_pos_left lower (Nat.pow_pos (by decide))
      _ = 5 ^ (W5 + (W2 + 1)) * A5 := by rw [Nat.pow_add 5 W5 (W2+1), Nat.mul_assoc]

#print axioms twoSourceCaps

end Erdos1052.ScalarRootCaps
