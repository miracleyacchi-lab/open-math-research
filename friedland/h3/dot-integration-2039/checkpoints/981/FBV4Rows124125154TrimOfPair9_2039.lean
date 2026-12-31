import FBV4QR154GridPaidOfPair9_2039
import FA13211322FB124125FinalTrim2039

/- Exact current root refinement with only real pair9 witness explicit.
   The FA 13×21/22 cut and the two already paid FB rows are unchanged. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def PostDPFBMinusRows124125154OfPair9_2039 (h9:FBOriginalV24.V4LocalWitness 9):Scope :=
  gridPaidCheckResidual2039 (gridPaidOrChecker2039
    [FBOriginalV24.v4_row125_paid_actual2039, FBOriginalV24.v4_row124_paid_actual2039,
      FBOriginalV24.v4_row154_paid_of_pair9_2039 h9])

theorem FB_postDP_rows124125154_trim_of_pair9_2039 (h9:FBOriginalV24.V4LocalWitness 9):
    Box193 PostDPFB2039 ↔ Box193 (PostDPFBMinusRows124125154OfPair9_2039 h9) :=
  box193_gridPaidCheckResidual_iff2039 (gridPaidOrChecker2039
    [FBOriginalV24.v4_row125_paid_actual2039, FBOriginalV24.v4_row124_paid_actual2039,
      FBOriginalV24.v4_row154_paid_of_pair9_2039 h9])

theorem finite1275_postDP_rows124125154_width13211322_trim_of_pair9_2039
    (h9:FBOriginalV24.V4LocalWitness 9):
    finite1275 ↔ Box193 PostDPFAMinus132113222039 ∧
      Box193 (PostDPFBMinusRows124125154OfPair9_2039 h9) :=
  finite1275_postDP_rows124125_width13211322_trim2039.trans
    (and_congr Iff.rfl (FB_postDP_rows124125_trim2039.symm.trans
      (FB_postDP_rows124125154_trim_of_pair9_2039 h9)))

#print axioms PostDPFBMinusRows124125154OfPair9_2039
#print axioms FB_postDP_rows124125154_trim_of_pair9_2039
#print axioms finite1275_postDP_rows124125154_width13211322_trim_of_pair9_2039
end RectangularH3.DotFiniteNarrow2039
