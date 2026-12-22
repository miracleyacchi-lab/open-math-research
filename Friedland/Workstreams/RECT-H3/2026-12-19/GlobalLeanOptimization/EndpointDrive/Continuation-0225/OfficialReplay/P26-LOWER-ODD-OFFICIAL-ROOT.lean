import EvenOwnerTwoAltCut0143
import LowerOddValid0225
namespace RectangularH3.Backwards107
def scopeAfterLowerOddBoundary0225 : Scope :=
  afterHit scopeAfterEvenOwnerTwoAlt0143 lowerOddBoundaryHit0225

theorem official_after_lower_odd_boundary0225 :
    H3Exact ↔ Ends scopeAfterLowerOddBoundary0225 :=
  official_after_even_owner_two_alt0143.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_lower_odd_boundary0225)).trans all_iff_ends)

#print axioms official_after_lower_odd_boundary0225
end RectangularH3.Backwards107
