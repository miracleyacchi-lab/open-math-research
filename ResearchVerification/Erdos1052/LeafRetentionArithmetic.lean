import Mathlib

namespace ResearchVerification.Erdos1052.LeafRetentionArithmetic

theorem affine_cofactor_bound (z p m b s : ℤ)
    (hp : 1 ≤ p) (hb : b < m) (hs : s ≤ m + b + 1)
    (he : z + 1 = m * p - b) :
    s * (p - 1) ≤ 2 * z := by
  have h1 : s ≤ 2 * m := by omega
  have h2 : m * (p - 1) ≤ z := by nlinarith [he]
  calc
    s * (p - 1) ≤ (2 * m) * (p - 1) :=
      mul_le_mul_of_nonneg_right h1 (by omega)
    _ = 2 * (m * (p - 1)) := by ring
    _ ≤ 2 * z := by linarith

theorem affine_square_bound (z p m b l k c : ℤ)
    (hp : 1 ≤ p) (hb : b < m) (he : z + 1 = m * p - b)
    (hl : l * k ≤ m + b + 1) (hc : p + 1 = l * c)
    (hn : 0 ≤ c) :
    k * (p ^ 2 - 1) ≤ 2 * z * c := by
  have h1 := affine_cofactor_bound z p m b (l * k) hp hb hl he
  calc
    k * (p ^ 2 - 1) = k * ((p + 1) * (p - 1)) := by ring
    _ = (l * k) * (p - 1) * c := by rw [hc]; ring
    _ ≤ (2 * z) * c := mul_le_mul_of_nonneg_right h1 hn

#print axioms affine_cofactor_bound
#print axioms affine_square_bound

end ResearchVerification.Erdos1052.LeafRetentionArithmetic
