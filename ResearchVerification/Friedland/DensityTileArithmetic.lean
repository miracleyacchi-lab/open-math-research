import Mathlib

namespace ResearchVerification.Friedland

/-- The density 10/7 stays below the last subcritical triple mark count. -/
theorem densityTenSeventhsSubcritical (m u : ℕ) (hm : 8 ≤ m)
    (hu : 7 * u ≤ 3 * m) : 2 * u + 2 ≤ m := by
  omega

/-- Merging one normal block repairs a residual width that is too small. -/
theorem densityRepair (W U w v : ℤ) (hW : W = 2 * U + 3)
    (hw : 2 * v + 1 ≤ w) : 2 * (v + U) + 4 ≤ w + W := by
  omega

/-- The rational upper density of the normal tile, written as an exact budget. -/
theorem densityNormalDiagonalBudget (n : ℤ) :
    3 * (6*n+3)^2 - (9*n+3)*(2*(6*n+3)+1) = 9*n+6 := by
  ring

/-- Rectangular strip inequality before the final ceiling correction. -/
theorem densityRectangularStripProduct (a b c : ℤ) (hb : 0 ≤ b)
    (h : 11*c ≤ 10*(a+b-2)) : 21*b*c ≤ 10*b*(a+b+c-2) := by
  nlinarith [mul_nonneg hb (show 0 ≤ 10*(a+b-2)-11*c by omega)]

#print axioms densityTenSeventhsSubcritical
#print axioms densityRepair
#print axioms densityNormalDiagonalBudget
#print axioms densityRectangularStripProduct

end ResearchVerification.Friedland
