import Mathlib

namespace ResearchVerification.Erdos1052.SignedPathRank

/-- The integer cross-product of unequal rational representatives has a unit gap. -/
theorem cross_product_gap (u v x y : ℤ) (h : u * y ≠ x * v) :
    1 ≤ |u * y - x * v| := by
  have hn : u * y - x * v ≠ 0 := sub_ne_zero.mpr h
  rcases le_or_gt 0 (u * y - x * v) with hp | hp
  · rw [abs_of_nonneg hp]
    omega
  · rw [abs_of_neg hp]
    omega

/-- A unique odd summand plus a multiple of two cannot cancel modulo two. -/
theorem unique_minimum_two (u v : ℤ) (k : ℕ)
    (hu : u % 2 = 1) (hk : 1 ≤ k) :
    (u + 2 ^ k * v) % 2 = 1 := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, k = l + 1 := ⟨k - 1, by omega⟩
  rw [hl, pow_succ]
  have he : (2 : ℤ) ^ l * 2 * v = 2 * ((2 : ℤ) ^ l * v) := by ring
  rw [he]
  omega

/-- Two distinct parity classes cannot give an even sum. -/
theorem odd_even_sum (u v : ℤ) (hu : u % 2 = 1) (hv : v % 2 = 0) :
    (u + v) % 2 = 1 := by omega

end ResearchVerification.Erdos1052.SignedPathRank

#print axioms ResearchVerification.Erdos1052.SignedPathRank.cross_product_gap
#print axioms ResearchVerification.Erdos1052.SignedPathRank.unique_minimum_two
#print axioms ResearchVerification.Erdos1052.SignedPathRank.odd_even_sum
