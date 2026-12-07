import Mathlib

namespace ResearchVerification

/-- Signed expected conormal budget for singleton and two-width satellite blocks. -/
theorem uniformSatelliteBudget (u v e : ℤ) :
    3 * (v + 2 * u) * (v + 2 * u + e) -
        (v + 3 * u) * (2 * (v + 2 * u) + e + 1) =
      v * (v - 1) + u * (2 * v - 3) + e * (2 * v + 3 * u) := by
  ring

/-- The fixed six-width/eight-mark anchor has the same signed budget for v=2. -/
theorem uniformSatelliteSixAnchor (u e : ℤ) :
    3 * (6 + 2 * u) * (6 + 2 * u + e) -
        (8 + 3 * u) * (2 * (6 + 2 * u) + e + 1) =
      4 + u + e * (10 + 3 * u) := by
  ring

/-- The generic anchor plus all satellite sectors conserve the expected budget. -/
theorem uniformSatelliteAnchorBudget (h t u e : ℤ) :
    3 * (h + 2 * u) * (h + 2 * u + e) -
        (t + 3 * u) * (2 * (h + 2 * u) + e + 1) =
      (3 * h ^ 2 - t * (2 * h + 1)) + u * (2 * (3 * h - 2 * t) - 3) +
        e * (3 * h - t + 3 * u) := by
  ring

#print axioms uniformSatelliteBudget
#print axioms uniformSatelliteSixAnchor
#print axioms uniformSatelliteAnchorBudget

end ResearchVerification
