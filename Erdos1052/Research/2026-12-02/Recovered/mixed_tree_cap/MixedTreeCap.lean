import Mathlib

/- Arithmetic bridge candidates only. The closure certificate is checked by
Python, not by Lean. This file has not been compiled in this environment. -/
namespace MixedTreeCap

theorem leaf_alphabet (p m : ℕ) (hp : 1 < p)
    (hm : m = 2 ∨ m = 8 ∨ m = 20 ∨ m = 32) (h : p + 1 = m) :
    p = 7 ∨ p = 19 ∨ p = 31 := by
  rcases hm with hm | hm | hm | hm <;> omega

theorem signed_half_product (u : ℤ) :
    (2*u^2 - 2*u + 1)*(2*u^2 + 2*u + 1) = 4*u^4 + 1 := by
  ring

theorem root_product_cap (N v R B : ℕ) (hv : v ≤ 2)
    (hR : R ≤ B) (hN : N = 5^v * R) : N ≤ 25 * B := by
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> norm_num at hN <;> nlinarith

theorem quotient_lower_bound (x y Q : ℝ) (hx : 1 ≤ x) (hy : 0 < y)
    (h : (x+1)*Q = x*y+1) : y/2 < Q := by
  have hxy : 0 ≤ (x-1)*y := mul_nonneg (by linarith) (le_of_lt hy)
  have hp : 0 < x+1 := by linarith
  have hlt : (y/2)*(x+1) < Q*(x+1) := by nlinarith
  exact (mul_lt_mul_right hp).mp hlt

end MixedTreeCap

#print axioms MixedTreeCap.leaf_alphabet
#print axioms MixedTreeCap.signed_half_product
#print axioms MixedTreeCap.root_product_cap
#print axioms MixedTreeCap.quotient_lower_bound
