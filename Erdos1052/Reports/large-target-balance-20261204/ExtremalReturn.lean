import Std

namespace Erdos1052.ExtremalReturn

/-- Rigidity of the affine path when a self-return attains half the exponent. -/
theorem extremalCoefficients (B m k : Nat) (big : 3 ≤ B) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (bound : m * (k * B - 1) ≤ B) : m = 1 ∧ k = 1 := by
  have lo := Nat.mul_le_mul_right (k*B-1) hm
  rw [Nat.one_mul] at lo
  have k_eq : k = 1 := by
    by_cases small : k = 1
    · exact small
    have h := Nat.mul_le_mul_right B (show 2 ≤ k by omega)
    omega
  subst k
  rw [Nat.one_mul] at bound
  by_cases small : m = 1
  · exact ⟨small,rfl⟩
  have h := Nat.mul_le_mul_right (B-1) (show 2 ≤ m by omega)
  omega

/-- Integer exponent comparison at the end of the cyclotomic size estimate.
    Phi denotes the integer totient value supplied by the preceding estimate. -/
theorem roundExponent (b t g w phi : Nat) (base : 1 < b) (gap : t = 2*w+g)
    (size : b^t+1 < b^(2*g+phi+1)) : 4*w ≤ t+phi := by
  have hlt : b^t < b^(2*g+phi+1) := by omega
  have he := (Nat.pow_lt_pow_iff_right base).mp hlt
  omega

#print axioms extremalCoefficients
#print axioms roundExponent
end Erdos1052.ExtremalReturn
