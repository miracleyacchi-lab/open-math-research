import Mathlib

namespace ResearchVerification.Erdos1052.LowLeafHullArithmetic

/-- The small-core comparison has a strictly positive product error. -/
theorem lowLeafHull_small_product_error (x y t : ℚ)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hx0 : 0 ≤ x)
    (hx : x ≤ t / 8) (hy : y ≤ t / 8) :
    (1 + x) * (1 + y) - 1 < t := by
  have hyt : y ≤ 1 := by linarith
  have hxy : x * y ≤ x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hyt hx0
  nlinarith

/-- A positive lower separation excludes a nonzero small correction. -/
theorem lowLeafHull_gap_contradiction (z t : ℚ)
    (hgap : z ≠ 1 → t < |z - 1|)
    (hsmall : |z - 1| < t) : z = 1 := by
  by_contra hn
  exact (not_lt_of_ge (le_of_lt hsmall)) (hgap hn)

/-- A reciprocal-product envelope converts small total leaf weight into loss. -/
theorem lowLeafHull_envelope (s f : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hf : (1 - s) * f ≤ 1) : f - 1 ≤ 2 * s := by
  have hn : 0 ≤ s * (1 - 2 * s) := mul_nonneg hs0 (by linarith)
  have hpos : 0 < 1 - s := by linarith
  have hcross : (1 - s) * f ≤ (1 - s) * (1 + 2 * s) := by nlinarith
  have hle : f ≤ 1 + 2 * s := by
    by_contra hnot
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hpos
    exact (not_lt_of_ge hcross) hlt
  linarith

#print axioms lowLeafHull_small_product_error
#print axioms lowLeafHull_gap_contradiction
#print axioms lowLeafHull_envelope

end ResearchVerification.Erdos1052.LowLeafHullArithmetic
