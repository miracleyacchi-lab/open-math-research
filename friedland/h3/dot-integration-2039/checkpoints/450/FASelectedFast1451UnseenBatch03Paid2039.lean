import FASelectedFast1451Pilot109Paid2039

/-! SOURCE ONLY, exact previously unseen rows indices 5..7 of the
already accepted literal 71-donor/8-row data object. The old Row.check and
accepted row index0 are not evaluated. This source checks only 3 new
Row.fastCheck gates and consumes actual original geometry on old Row.valid.
No width evaluation, no true residual count. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1314FastPilot1092039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

noncomputable def batch03Row2039 (i : Fin 3) : RType :=
  rows[i.val+5]'(by change i.val+5 < 8; omega)

theorem batch03AllFastChecked2039 : ∀ i : Fin 3, RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck donors (batch03Row2039 i)=true := by
  decide +kernel

theorem batch03AllOldValid2039 : ∀ i : Fin 3, valid2039 (batch03Row2039 i) :=
  fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound donors (batch03Row2039 i) (batch03AllFastChecked2039 i)

def batch03Lookup2039 (x : RankRow2039) : Option (Fin 3) :=
  if x.a=13 ∧ x.b=16 ∧ x.r=126 then some ⟨0,by decide⟩ else
  if x.a=13 ∧ x.b=17 ∧ x.r=126 then some ⟨1,by decide⟩ else
  if x.a=13 ∧ x.b=17 ∧ x.r=132 then some ⟨2,by decide⟩ else
  none

noncomputable def batch03PaidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors)
    batch03Row2039 batch03Lookup2039 batch03AllOldValid2039

#print axioms batch03AllFastChecked2039
#print axioms batch03AllOldValid2039
#print axioms batch03PaidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1314FastPilot1092039
