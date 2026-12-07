import Mathlib

namespace ResearchVerification

/-- Rational margins of the path-envelope proof; enumeration itself is external. -/
theorem anchor_divisor_budget :
    (33 : ℚ) / 20 + 129 / 100 < 3 ∧
    (22 : ℚ) / 21 + 188 / 100 < 3 ∧
    (22 : ℚ) / 21 + 91 / 100 < 2 := by
  norm_num

/-- Two incomparable positive integer subtrees under budget three have unit excess. -/
theorem anchor_divisor_two_incomparable (x y : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hs : x + y < 3) : x = 1 ∧ y = 1 := by
  omega

/-- Three possible laminar placements of an off-path invisible subtree. -/
theorem anchor_divisor_no_third (x y z : ℕ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 3) (hz : 0 < z)
    (hcase : z < x ∨ x + z < y ∨ y + z < 3) : False := by
  omega

/-- Least-prime-factor geometry used in the composite oddpart argument. -/
theorem anchor_divisor_square (b l t : ℕ)
    (hb : 1 ≤ b) (hlt : l ≤ t) : b * (l * t) ≤ (b * t)^2 := by
  have ht : t ≤ b * t := by
    calc
      t = 1 * t := by simp
      _ ≤ b * t := Nat.mul_le_mul_right t hb
  calc
    b * (l * t) = (b * t) * l := by ring
    _ ≤ (b * t) * (b * t) := Nat.mul_le_mul_left _ (hlt.trans ht)
    _ = (b * t)^2 := (pow_two _).symm

/-- Parity of the integer-root derivative recurrence after clearing odd denominators. -/
theorem anchor_divisor_parity (H k s t : ℕ)
    (h : H + 2*t = k + 2*s) : H % 2 = k % 2 := by
  omega

#print axioms anchor_divisor_budget
#print axioms anchor_divisor_two_incomparable
#print axioms anchor_divisor_no_third
#print axioms anchor_divisor_square
#print axioms anchor_divisor_parity

end ResearchVerification
