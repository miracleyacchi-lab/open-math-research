import QRW13SmallBankArithmeticV5_2039
import FinitePostDPGridPaidChecksOr2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.W13SmallBankPaid2039
open RectangularH3.DotFiniteCoverage2039 FAHall2039
noncomputable section
def common25PaidRecord : GridPaidSoundChecker2039 PostDPFA2039 where
  check:=fun x=>qrNativeRosterHit2039 rows x.a x.b x.r
  sound:=paidActual

theorem rowCount : rows.length=25 := by decide +kernel
theorem rankRowsNodup : (rows.map qrNativeKeyRankRow2039).Nodup := by decide +kernel

#print axioms common25PaidRecord
#print axioms rowCount
#print axioms rankRowsNodup
end
end RectangularH3.DotFiniteNarrow2039.W13SmallBankPaid2039
