import QRW13SmallBankPaidV5_2039
import QRNativeRosterCertificatesChunk00_2039
namespace RectangularH3.DotFiniteNarrow2039.W13SmallBankPaid2039
open FAHall2039
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem firstSubsetCheck : firstRows.all (fun z=>decide (z∈qrNativeRosterChunk00_2039))=true := by decide +kernel
theorem firstChecked : firstRows.all qrNativeKeyOK2039=true := by
  apply List.all_eq_true.mpr
  intro z hz
  have hz0:z∈qrNativeRosterChunk00_2039:=of_decide_eq_true (List.all_eq_true.mp firstSubsetCheck z hz)
  exact List.all_eq_true.mp qrNativeRosterChunk00OK2039 z hz0
theorem middleDataExact : middleRows=qrNativeRosterChunk01_2039 := rfl
theorem middleChecked : middleRows.all qrNativeKeyOK2039=true := by decide +kernel
theorem lastChecked : lastRows.all qrNativeKeyOK2039=true := by decide +kernel
theorem rowsChecked : rows.all qrNativeKeyOK2039=true := by simp [rows,List.all_append,firstChecked,middleChecked,lastChecked]
theorem paidActual {B:RectangularH3.Backwards107.Scope} (x:RectangularH3.DotFiniteCoverage2039.RankRow2039)
    (hit:qrNativeRosterHit2039 rows x.a x.b x.r=true) :
    RectangularH3.DotFiniteNarrow2039.ExactGridRowCover2039 B x :=
  paid rowsChecked x hit
#print axioms paidActual
#print axioms firstSubsetCheck
#print axioms firstChecked
#print axioms middleDataExact
#print axioms middleChecked
#print axioms lastChecked
#print axioms rowsChecked
end RectangularH3.DotFiniteNarrow2039.W13SmallBankPaid2039
