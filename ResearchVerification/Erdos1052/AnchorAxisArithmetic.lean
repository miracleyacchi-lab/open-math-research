import Mathlib

namespace ResearchVerification.Erdos1052.AnchorAxis

/-- A composite odd part yields a proper active divisor of at least square-root scale. -/
theorem composite_divisor_square (b r t : ℕ) (hb : 1 ≤ b) (hrt : r ≤ t) :
    b * r * t ≤ (b * t)^2 := by
  have ht : t ≤ b * t := by
    calc
      t = 1 * t := by simp
      _ ≤ b * t := Nat.mul_le_mul_right t hb
  calc
    b * r * t = (b * t) * r := by ring
    _ ≤ (b * t) * (b * t) := Nat.mul_le_mul_left _ (le_trans hrt ht)
    _ = (b * t)^2 := by rw [pow_two]

/-- The algebraic signed factorization with y²=2x. -/
theorem signed_factor_identity (x y : ℤ) (h : y^2 = 2*x) :
    (x-y+1)*(x+y+1) = x^2+1 := by
  calc
    (x-y+1)*(x+y+1) = x^2+2*x+1-y^2 := by ring
    _ = x^2+1 := by rw [h]; ring

/-- Algebraic part of invisible-root descent. -/
theorem invisible_root_identity (p h c k : ℚ) (hp : 0 < p)
    (he : k = c + (h+c)/p) : (p+1)*c = (p+1)*k-(h+k) := by
  have he' : k*p = c*p+(h+c) := by
    calc
      k*p = (c+(h+c)/p)*p := by rw [he]
      _ = c*p+(h+c) := by rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hp)]
  nlinarith only [he']

/-- Fixed-transfer residue from the direct child 3 and even source multiplier. -/
theorem fixed_transfer_residue (a h y : ℕ) (ha : a = h+y)
    (ha6 : a % 6 = 2) (h2 : (h+1) % 2 = 0)
    (h3 : (h+1) % 3 = 2) : y % 6 = 1 := by
  omega

end ResearchVerification.Erdos1052.AnchorAxis

#print axioms ResearchVerification.Erdos1052.AnchorAxis.composite_divisor_square
#print axioms ResearchVerification.Erdos1052.AnchorAxis.signed_factor_identity
#print axioms ResearchVerification.Erdos1052.AnchorAxis.invisible_root_identity

#print axioms ResearchVerification.Erdos1052.AnchorAxis.fixed_transfer_residue
