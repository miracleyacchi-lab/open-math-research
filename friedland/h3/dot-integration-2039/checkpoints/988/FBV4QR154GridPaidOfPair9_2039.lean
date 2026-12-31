import FBV4QR124154GridPaid2039
import FBV4SameMarkedStructural8V3_2039
import FBV4Pair10SM27StructuralV4_2039
import FBV4Pair11SM27StructuralV4_2039

/- Exact row154 original offer/Grid/Paid bridge. Pair8,10,11 and all
   singleton receiver cases12..18 use existing actual objects. Pair9 is
   the ONLY explicit remaining obligation. No new cut or all-F claim. -/
namespace RectangularH3.FBOriginalV24
open RectangularH3 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem v4_row154_offer_of_pair9_2039 (h9:V4LocalWitness 9):V4OrbitOffer2039 27 27 154 :=
  v4_row154_offer_pending SM27Local.actual_same_pair h9
    SM27Pair10.actual_marked_singleton SM27Pair11.actual_marked_singleton

theorem v4_row154_grid_of_pair9_2039 (h9:V4LocalWitness 9):GridSpan 27 27 154 545 :=
  v4_row154_grid_pending SM27Local.actual_same_pair h9
    SM27Pair10.actual_marked_singleton SM27Pair11.actual_marked_singleton

def v4_row154_paid_of_pair9_2039 (h9:V4LocalWitness 9):GridPaidSoundChecker2039 PostDPFB2039 :=
  v4_row154_paid_pending SM27Local.actual_same_pair h9
    SM27Pair10.actual_marked_singleton SM27Pair11.actual_marked_singleton

#print axioms v4_row154_offer_of_pair9_2039
#print axioms v4_row154_grid_of_pair9_2039
#print axioms v4_row154_paid_of_pair9_2039
end RectangularH3.FBOriginalV24
