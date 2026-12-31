import FBV4QR124GridPaidClosed2039
import FBV4Row125PaidTrim2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def PostDPFBMinusRows1241252039 : Scope :=
  gridPaidCheckResidual2039 (gridPaidOrChecker2039 [FBOriginalV24.v4_row125_paid_actual2039,FBOriginalV24.v4_row124_paid_actual2039])

theorem FB_postDP_rows124125_trim2039 : Box193 PostDPFB2039 ↔ Box193 PostDPFBMinusRows1241252039 :=
  box193_gridPaidCheckResidual_iff2039 (gridPaidOrChecker2039 [FBOriginalV24.v4_row125_paid_actual2039,FBOriginalV24.v4_row124_paid_actual2039])

theorem finite1275_postDP_rows124125_trim2039 :
    finite1275 ↔ Box193 PostDPFA2039 ∧ Box193 PostDPFBMinusRows1241252039 :=
  trimFinite1275_BothDP29.trans (and_congr Iff.rfl FB_postDP_rows124125_trim2039)

#print axioms PostDPFBMinusRows1241252039
#print axioms FB_postDP_rows124125_trim2039
#print axioms finite1275_postDP_rows124125_trim2039
end RectangularH3.DotFiniteNarrow2039
