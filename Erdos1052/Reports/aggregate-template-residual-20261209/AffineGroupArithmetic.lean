import Mathlib

namespace ResearchVerification
namespace Erdos1052

/-- The elementary power identity used to group affine source roots.
    This does not formalize the S-unit estimate or prove H2. -/
theorem affine_group_power_relation {R : Type*} [CommRing R]
    (b A D : R) (n h : ℕ) (hs : b ^ n = -1)
    (ha : A * b ^ h = D) :
    A ^ (2*n) = D ^ (2*n) := by
  have h2 : b ^ (2*n) = 1 := by
    calc
      b ^ (2*n) = (b ^ n)^2 := by rw [Nat.mul_comm 2 n, pow_mul]
      _ = 1 := by rw [hs]; ring
  have h3 : (b^h)^(2*n) = 1 := by
    calc
      (b^h)^(2*n) = b^(h*(2*n)) := (pow_mul b h (2*n)).symm
      _ = b^((2*n)*h) := by rw [Nat.mul_comm h (2*n)]
      _ = (b^(2*n))^h := pow_mul b (2*n) h
      _ = 1 := by simp [h2]
  calc
    A^(2*n) = A^(2*n)*(b^h)^(2*n) := by rw [h3,mul_one]
    _ = (A*b^h)^(2*n) := (mul_pow A (b^h) (2*n)).symm
    _ = D^(2*n) := by rw [ha]

#print axioms affine_group_power_relation
end Erdos1052
end ResearchVerification
