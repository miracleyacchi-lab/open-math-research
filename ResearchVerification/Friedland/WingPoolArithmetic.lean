import Mathlib

namespace ResearchVerification.Friedland.WingPoolArithmetic

/-- Pooling removes the dependence of the residual width on the number of wings. -/
theorem pooledBand (k d e : ℕ) (hk : 1 ≤ k) (he : e < 2) :
    e + (if d = 0 then 0 else k - 1) ≤ k := by
  split <;> omega

/-- A single mixed probe plus at most one additional probe suffices for two remainders. -/
theorem mixedRemainders (w e g : ℕ) (he : e < w) (hg : g < w) :
    e + g < 2 * w ∧ e + g - min w (e + g) < w := by
  constructor
  · omega
  · by_cases h : e + g ≤ w
    · rw [min_eq_right h]
      omega
    · rw [min_eq_left (by omega : w ≤ e + g)]
      omega

/-- Integer bookkeeping for combined full and mixed probe prefixes. -/
theorem combinedBudget (w C J f u e v g : ℤ) :
    J * (w * f) + (w * u + e) + (w * v + g) + w * C =
      w * (C + J * f + u + v) + (e + g) := by
  ring

end ResearchVerification.Friedland.WingPoolArithmetic
