import FBV4QR154GridPaidOfPair9_2039
import FBV4DistinctPair9OriginalCompoundV3_2039
import FA13211322FB124125FinalTrim2039

/- Exact final row154 and official F1275 trim, original V4 pair9 now
   independently accepted. Preserve FA13×21/22 and FB124/125 exactly. -/
namespace RectangularH3.FBOriginalV24
open RectangularH3 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem v4_row154_offer_actual2039 : V4OrbitOffer2039 27 27 154 :=
  v4_row154_offer_of_pair9_2039 v4_local_pair9_distinct_structural2039

theorem v4_row154_grid_actual2039 : GridSpan 27 27 154 545 :=
  v4_row154_grid_of_pair9_2039 v4_local_pair9_distinct_structural2039

def v4_row154_paid_actual2039 : GridPaidSoundChecker2039 PostDPFB2039 :=
  v4_row154_paid_of_pair9_2039 v4_local_pair9_distinct_structural2039

#print axioms v4_row154_offer_actual2039
#print axioms v4_row154_grid_actual2039
#print axioms v4_row154_paid_actual2039
end RectangularH3.FBOriginalV24

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def PostDPFBMinusRows1241251542039 : Scope :=
  gridPaidCheckResidual2039 (gridPaidOrChecker2039
    [FBOriginalV24.v4_row125_paid_actual2039,FBOriginalV24.v4_row124_paid_actual2039,
      FBOriginalV24.v4_row154_paid_actual2039])

theorem FB_postDP_rows124125154_trim2039 :
    Box193 PostDPFB2039 ↔ Box193 PostDPFBMinusRows1241251542039 :=
  box193_gridPaidCheckResidual_iff2039 (gridPaidOrChecker2039
    [FBOriginalV24.v4_row125_paid_actual2039,FBOriginalV24.v4_row124_paid_actual2039,
      FBOriginalV24.v4_row154_paid_actual2039])

theorem finite1275_postDP_rows124125154_width13211322_trim2039 :
    finite1275 ↔ Box193 PostDPFAMinus132113222039 ∧ Box193 PostDPFBMinusRows1241251542039 :=
  finite1275_postDP_rows124125_width13211322_trim2039.trans
    (and_congr Iff.rfl (FB_postDP_rows124125_trim2039.symm.trans FB_postDP_rows124125154_trim2039))

#print axioms PostDPFBMinusRows1241251542039
#print axioms FB_postDP_rows124125154_trim2039
#print axioms finite1275_postDP_rows124125154_width13211322_trim2039
end RectangularH3.DotFiniteNarrow2039
