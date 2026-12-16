import Mathlib.Tactic.FinCases
import TernaryTangent
import TernaryParts
import Gap4_12_15Plane0
import Gap4_12_15Plane1
import Gap4_12_15Plane2
import Gap4_12_15Plane3

namespace RectangularH3.Ternary.Gap4_12_15

theorem witnessCheck : check D 4 12 15 25 = true := by
  unfold check
  apply checked_of_each
  intro i
  fin_cases i
  · exact plane0
  · exact plane1
  · exact plane2
  · exact plane3

theorem exact_grid : GridSpan 4 12 15 (expected 4 12 15) :=
  ternary_grid (by decide) witnessCheck

#print axioms exact_grid
end RectangularH3.Ternary.Gap4_12_15
