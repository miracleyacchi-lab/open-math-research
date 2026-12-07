import Mathlib

namespace ResearchVerification

/-- Exact signed budget for an arbitrary first dimension and width-two satellites. -/
theorem generalSatelliteSignedBudget (d v q e : ℤ) :
    d * (v + 2 * q) * (v + 2 * q + e) -
        (v + d * q) * (d + 2 * (v + 2 * q) + e - 2) =
      (d - 2) * v * (v - 1) + (d - 2) * q * (2 * v - d) +
        e * ((d - 1) * v + d * q) := by
  ring

/-- Four-slice anchor, ordinary singleton blocks and satellites have conserved budget. -/
theorem quadrupleAnchorSignedBudget (h t s q e : ℤ) :
    4 * (h + s + 2 * q) * (h + s + 2 * q + e) -
        (t + s + 4 * q) * (2 * (h + s + 2 * q) + e + 2) =
      (4 * h ^ 2 - t * (2 * h + 2)) + 2 * s * (s - 1) +
        2 * s * (3 * h - t) + 4 * q * (2 * h - t + s - 2) +
        e * (4 * h - t + 3 * s + 4 * q) := by
  ring

/-- The signed local residual is controlled by the fractional allocation and global slack. -/
theorem mergedGroupSlackIdentity (a r L H d t : ℤ) :
    a * (d * H - L * t) = L * (d * r - a * t) - d * (r * L - a * H) := by
  ring

#print axioms generalSatelliteSignedBudget
#print axioms quadrupleAnchorSignedBudget
#print axioms mergedGroupSlackIdentity

end ResearchVerification
