import SteinerThirteenGate23
import BinaryExpandedGate22
import OddTailGate21

namespace RectangularH3.ShortPencil.Steiner

theorem projection13_certified : ThirteenCertified 28 353 1901 := by decide +kernel

/-- A genuine third-axis projection with a nonzero exterior remainder:
head 13, 634 planes, 8242 marks, c=1902−1. -/
theorem projection13_grid : GridSpan 28 353 1901 8242 :=
  thirteen_certified_grid projection13_certified

theorem projection13_scope :
    Strict 28 353 1901 ∧ L 28 353+5≤1901 ∧ 1901%3≠0 ∧ (353-13)%3=1 :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩

theorem projection13_separation :
    ¬ ExpandedBinaryCertified 28 353 1901 ∧ ¬ Tri.Certified 28 353 1901 ∧
    ¬ Wide.Certified 28 353 1901 ∧ ¬ Wide.OddCertified 28 353 1901 ∧
    ¬ Boundary.Matching.Covers 28 353 1901 := by
  unfold Boundary.Matching.Covers Boundary.Matching.Gate
  decide +kernel

#print axioms projection13_grid
#print axioms projection13_separation
end RectangularH3.ShortPencil.Steiner
