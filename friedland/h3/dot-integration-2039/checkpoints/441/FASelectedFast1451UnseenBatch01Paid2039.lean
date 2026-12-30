import FASelectedFast1451Pilot109Paid2039

/-! SOURCE ONLY, exact previously unseen rows indices 1..2 of the
already accepted literal 71-donor/8-row data object. The old Row.check and
accepted row index0 are not evaluated. This source checks only 2 new
Row.fastCheck gates and consumes actual original geometry on old Row.valid.
No width evaluation, no true residual count. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1314FastPilot1092039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

noncomputable def batch01Row2039 (i : Fin 2) : RType :=
  rows[i.val+1]'(by change i.val+1 < 8; omega)

theorem batch01AllFastChecked2039 : ∀ i : Fin 2, RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck donors (batch01Row2039 i)=true := by
  decide +kernel

theorem batch01AllOldValid2039 : ∀ i : Fin 2, valid2039 (batch01Row2039 i) :=
  fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound donors (batch01Row2039 i) (batch01AllFastChecked2039 i)

def batch01Lookup2039 (x : RankRow2039) : Option (Fin 2) :=
  if x.a=13 ∧ x.b=15 ∧ x.r=114 then some ⟨0,by decide⟩ else
  if x.a=13 ∧ x.b=16 ∧ x.r=122 then some ⟨1,by decide⟩ else
  none

noncomputable def batch01PaidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors)
    batch01Row2039 batch01Lookup2039 batch01AllOldValid2039

#print axioms batch01AllFastChecked2039
#print axioms batch01AllOldValid2039
#print axioms batch01PaidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1314FastPilot1092039
