import FASelected1321DirectFiveData2039

/-! SOURCE ONLY single direct row actual original checker; avoid high
memory from per-packet injectivity/pair and seat-load finite reductions.
No other row re-evaluated. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1321SelectedDirectFive2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

noncomputable def row1732039 : RType := rowAt2039 ⟨1,by decide⟩

theorem checked1732039 : RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.check donors row1732039=true := by
  decide +kernel

theorem valid1732039 : valid2039 row1732039 :=
  RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.check_sound donors row1732039 checked1732039

def lookup1732039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=21 ∧ x.r=173 then some ⟨0,by decide⟩ else none

noncomputable def paid1732039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.grid_of_direct_row donors)
    (fun _ : Fin 1=>row1732039) lookup1732039 (fun _=>valid1732039)

#print axioms checked1732039
#print axioms valid1732039
#print axioms paid1732039
end RectangularH3.DotFiniteNarrow2039.FA1321SelectedDirectFive2039
