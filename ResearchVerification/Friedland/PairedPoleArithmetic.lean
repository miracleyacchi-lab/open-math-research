import Mathlib

namespace ResearchVerification

/-- The least multiple of four not below the requested residue count. -/
theorem pairedPole_rounding (D : ℕ) :
    D ≤ 4 * ((D + 3) / 4) ∧ 4 * ((D + 3) / 4) ≤ D + 3 := by
  omega

/-- Exact square-format dimension decomposition, independent of geometric construction. -/
theorem pairedPole_square_identity (s m : ℤ) :
    s * m * m = s * (m - (s - 1)) * (m + s - 1) + s * (s - 1)^2 := by
  ring

/-- Bounds on the exact quotient once its remaining positive numerator fits. -/
theorem pairedPole_square_budget (s m : ℤ)
    (hp : 0 < s * (s - 1)^2) (hb : s * (s - 1)^2 ≤ m + s - 1) :
    s * (m - (s - 1)) * (m + s - 1) < s * m * m ∧
    s * m * m ≤ (s * (m - (s - 1)) + 1) * (m + s - 1) := by
  rw [pairedPole_square_identity s m]
  constructor
  · linarith
  · nlinarith

end ResearchVerification
