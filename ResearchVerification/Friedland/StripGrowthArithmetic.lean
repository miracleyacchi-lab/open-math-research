import Mathlib

namespace ResearchVerification.Friedland.StripGrowthArithmetic

/-- The additional coefficient count is exactly a whole number of probes. -/
theorem growthBudget (k w : ℤ) :
    (k + w) * (k + w - 1) * (w - 2) =
      k * (k - 1) * (w - 2) + w * ((2 * k + w - 1) * (w - 2)) := by
  ring

/-- Integer quotient/remainder is preserved by adding whole probes. -/
theorem shiftedDecomposition (D B w q d : ℤ) (h : D = w * q + d) :
    D + w * B = w * (q + B) + d := by
  rw [h]
  ring

/-- The seed index lies in the band of width w. -/
theorem seedBand (k w : ℕ) (hw : 0 < w) :
    w ≤ w + k % w ∧ w + k % w < 2 * w := by
  have hm := Nat.mod_lt k hw
  omega

/-- Interpolation into marked and unmarked nodes has the same coefficient budget. -/
theorem interpolationBudget (k w : ℤ) :
    k * ((k - 1) * (k - 2)) + (w - k) * (k * (k - 1)) =
      k * (k - 1) * (w - 2) := by
  ring

end ResearchVerification.Friedland.StripGrowthArithmetic
