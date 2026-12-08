import Mathlib

namespace ResearchVerification.Erdos1052

/-- Cross-multiplied small-source rational-gap estimate. -/
theorem frontier_rank_gap_small (b R m D : ℚ) (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hb : b + 1 ≤ 4 * R) (hD : m ≤ D) :
    m * ((b + 1) * R) ≤ D * (4 * R ^ 2) := by
  calc
    m * ((b + 1) * R) ≤ m * ((4 * R) * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hR) hm
    _ = m * (4 * R ^ 2) := by ring
    _ ≤ D * (4 * R ^ 2) := mul_le_mul_of_nonneg_right hD (by positivity)

/-- The large-source case has a stronger gap numerator. -/
theorem frontier_rank_gap_large (b R N : ℚ) (hR : 0 < R)
    (hb : 4 * R ≤ b) (hN : N ≤ 2 * R - 1) :
    b + 1 < 2 * (2 * b * R - (b + 1) * N) := by
  have hb1 : 0 ≤ b + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hN hb1
  nlinarith

#print axioms frontier_rank_gap_small
#print axioms frontier_rank_gap_large

end ResearchVerification.Erdos1052
