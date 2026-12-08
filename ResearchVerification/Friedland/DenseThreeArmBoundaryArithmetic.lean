import Mathlib

namespace ResearchVerification.Friedland

/-- The dense-boundary column budget remains valid after deleting radial labels. -/
theorem denseThreeArmBudgetMonotone (d p q k l h h0 : ℕ)
    (hcap : k * q + l * p ≤ d * h0) (hh : h0 ≤ h) :
    k * q + l * p ≤ d * h :=
  le_trans hcap (Nat.mul_le_mul_left d hh)

/-- The rectangular Fourier tile has a square reduced matrix. -/
theorem denseThreeArmCrossBudget (m : ℤ) :
    (m + 1) * (2 * m) = 2 * m * (m + 1) := by ring

/-- The square above the boundary has this exact lower-prefix excess. -/
theorem denseThreeArmAboveBudget (m : ℤ) :
    (m + 1) * (2 * m - 1) - 2 * m * m = m - 1 := by ring

/-- The two prefixes for the square below the boundary. -/
theorem denseThreeArmBelowBudget (m : ℤ) :
    2 * m * m - (m - 1) * (2 * m + 2) = 2 ∧
    (m - 1) * (2 * m + 3) - 2 * m * m = m - 3 := by
  constructor <;> ring

end ResearchVerification.Friedland
