import Mathlib

namespace ResearchVerification

/-- Two-dimensional tile capacity when each side has at least two tiles. -/
theorem anchorPair_tile_capacity (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    x + y ≤ x * y := by
  have h₁ : 2 * x ≤ y * x := Nat.mul_le_mul_right x hy
  have h₂ : 2 * y ≤ x * y := Nat.mul_le_mul_right y hx
  rw [Nat.mul_comm y x] at h₁
  omega

/-- Dimension budget in the two-anchors-per-relation case. -/
theorem anchorPair_budget (S η h s d : ℕ) (hh : 0 < h)
    (hs : s = 2 * h) (hd : d = S + η) (hw : s * η ≤ h * d) : η ≤ S := by
  by_contra! hlt
  have hm : h * S < h * η := Nat.mul_lt_mul_of_pos_left hlt hh
  rw [hs, hd, Nat.mul_assoc, Nat.mul_add] at hw
  omega

/-- The pair-sum deficit is two once the pair intersection is positive. -/
theorem anchorPair_cross_deficit (S η : ℕ) (hS : 2 ≤ S) (hη : S - 2 ≤ η) :
    2 * η - (η - (S - 2)) = S + η - 2 := by omega

end ResearchVerification
