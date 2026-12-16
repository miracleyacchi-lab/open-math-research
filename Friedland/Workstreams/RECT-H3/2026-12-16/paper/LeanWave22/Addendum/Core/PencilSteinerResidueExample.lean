import BinaryExpandedGate22
import BinarySteinerGate22
import OddTailGate21

namespace RectangularH3.ShortPencil.Steiner

/-- A literal, long-axis application genuinely needing a nonzero exterior
residue for this pencil route. -/
theorem residue_example_certified : ExpandedBinaryCertified 33 103 195 := by decide +kernel

theorem residue_example : GridSpan 33 103 195 2015 :=
  expanded_binary_certified_grid residue_example_certified

theorem residue_example_separates :
    ¬ BinaryCertified 33 103 195 ∧ ¬ Tri.Certified 33 103 195 ∧
    ¬ Wide.Certified 33 103 195 ∧ ¬ Wide.OddCertified 33 103 195 ∧
    ¬ Boundary.Matching.Covers 33 103 195 := by
  unfold Boundary.Matching.Covers Boundary.Matching.Gate
  decide +kernel

#print axioms residue_example
#print axioms residue_example_separates
end RectangularH3.ShortPencil.Steiner
