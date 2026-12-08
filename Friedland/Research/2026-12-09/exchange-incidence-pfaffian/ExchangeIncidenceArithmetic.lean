import Mathlib

namespace ResearchVerification.Friedland

/-- Arithmetic positivity used in the near-diagonal deletion reserve.
    This is a draft; no local compilation or axiom audit has been run. -/
theorem exchangeNearGap (a : ℚ) (ha : 257 ≤ a) :
    0 < 551 * a^2 - 135520 * a - 51200 := by
  have h : 0 ≤ a - 257 := sub_nonneg.mpr ha
  have h1 : 0 ≤ (551 : ℚ) * (a - 257)^2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have h2 : 0 ≤ (147694 : ℚ) * (a - 257) :=
    mul_nonneg (by norm_num) h
  nlinarith only [h1, h2]

/-- Arithmetic positivity used in the large-width deletion reserve. -/
theorem exchangeTailGap (a : ℚ) (ha : 257 ≤ a) :
    0 < 5 * a^2 - 126 * a + 32 := by
  have h : 0 ≤ a - 257 := sub_nonneg.mpr ha
  have h1 : 0 ≤ (5 : ℚ) * (a - 257)^2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have h2 : 0 ≤ (2444 : ℚ) * (a - 257) :=
    mul_nonneg (by norm_num) h
  nlinarith only [h1, h2]

/-- Arithmetic positivity used in the low-support incidence exclusion. -/
theorem exchangeSupportGap (a : ℚ) (ha : 512 ≤ a) :
    0 < 29 * a^2 - 14400 * a - 4000 := by
  have h : 0 ≤ a - 512 := sub_nonneg.mpr ha
  have h1 : 0 ≤ (29 : ℚ) * (a - 512)^2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have h2 : 0 ≤ (15296 : ℚ) * (a - 512) :=
    mul_nonneg (by norm_num) h
  nlinarith only [h1, h2]

end ResearchVerification.Friedland
