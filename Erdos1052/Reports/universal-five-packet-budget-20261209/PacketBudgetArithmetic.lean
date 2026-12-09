import Mathlib

/-!
Report-only arithmetic lemmas for the universal five-packet budget.
Not compiled in the current environment; not a formalization of H2.
-/

namespace Erdos1052Research.UniversalFivePacketBudget

theorem normalization_constants :
    (4 : ℚ) / 5 < 119 / 144 ∧
    (144 : ℚ) / 119 < 5 / 4 ∧
    (24 : ℚ) / 25 < (1 - (1 / 25)^3 / (1 - (1 / 25)^2)) / (1 + 1 / 25) ∧
    (1 + (1 : ℚ) / 25) / (1 - (1 / 25)^3 / (1 - (1 / 25)^2)) < 25 / 24 := by
  norm_num

theorem leaf_gap_constants :
    (32 : ℚ) / 31 < 238 / 225 ∧
    (20 : ℚ) / 19 * (500 / 499) * (18962 / 18961) < 238 / 225 ∧
    (128 : ℚ) / 119 < 8 / 7 ∧
    (25 : ℚ) / 24 < (28 / 25) * (349 / 350) * (1249 / 1250) := by
  norm_num

end Erdos1052Research.UniversalFivePacketBudget
