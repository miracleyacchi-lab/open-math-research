import Mathlib

namespace ResearchVerification.Friedland

/-- Number of actual projected products in the shared-normal chart. -/
theorem sharedNormalBasisBudget (p q w : ℤ) :
    q * (w - 1) + p * w = (q + p) * w - q := by
  ring

/-- The new perfect rectangular bridge, with twice the added width prescribed. -/
theorem sharedNormalPerfectBudget (d t u l : ℤ)
    (hu : 2 * u = t * (d - 4 + d * l)) :
    2 * (4 * t + (2 * d + 2) * u) =
      2 * d * t * (d - 3 + (d + 1) * l) := by
  calc
    2 * (4 * t + (2 * d + 2) * u) =
        8 * t + (2 * d + 2) * (2 * u) := by ring
    _ = 2 * d * t * (d - 3 + (d + 1) * l) := by rw [hu]; ring

end ResearchVerification.Friedland
