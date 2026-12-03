import Mathlib

namespace Erdos1052PairedPacketGrowth

/-- Cleared inequality for a positive fraction below one. -/
theorem below_one_cross (A D B : ℚ) (hA : A ≤ B)
    (hD : A + 1 ≤ D) (hB : 0 ≤ B) :
    A * (B + 1) ≤ B * D := by
  have h := mul_nonneg hB (show 0 ≤ D - A - 1 by linarith)
  nlinarith

/-- Cleared inequality for a positive fraction above one. -/
theorem above_one_cross (A D B : ℚ) (hD : D ≤ B)
    (hA : D + 1 ≤ A) (hB : 0 ≤ B) :
    (B + 1) * D ≤ B * A := by
  have h := mul_nonneg hB (show 0 ≤ A - D - 1 by linarith)
  nlinarith

/-- Cross multiplication for (1+1/B)(1-1/x) ≥ 1+1/(2B). -/
theorem gap_cross (B x : ℚ) (hx : 2 * (B + 1) ≤ x) :
    (2 * B + 1) * x ≤ 2 * (B + 1) * (x - 1) := by
  nlinarith

/-- Cheap binary packets after the Bernoulli estimate, in cleared form. -/
theorem binary_count_cross (B t S : ℚ) (hB : 0 < B)
    (hS : S < 3 / 2) (hsum : 2 * B + t ≤ 2 * B * S) : t < B := by
  have h := mul_lt_mul_of_pos_left hS (show 0 < 2 * B by positivity)
  nlinarith

/-- Cheap five-source packets after the Bernoulli estimate. -/
theorem five_count_cross (B t S : ℚ) (hB : 0 < B)
    (hS : S < 2) (hsum : 2 * B + t ≤ 2 * B * S) : t < 2 * B := by
  have h := mul_lt_mul_of_pos_left hS (show 0 < 2 * B by positivity)
  nlinarith

#print axioms below_one_cross
#print axioms above_one_cross
#print axioms gap_cross
#print axioms binary_count_cross
#print axioms five_count_cross

end Erdos1052PairedPacketGrowth
