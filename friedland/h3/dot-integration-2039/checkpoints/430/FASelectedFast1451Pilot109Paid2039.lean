import SelectedActualFAFastAggregateStage0012039
import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY exact unseen frozen 1451 row index1 (13,14,37,109).
Original eight-row/71-donor literal arrays unchanged; only row0 checked.
Use ACTUAL selected aggregate fastCheck_sound to prove SAME original
Row.valid, then already actual original grid_of_scalar_row. No old Row.check
re-evaluation, no other row, no prior accepted proof replay, no width .all. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1314FastPilot1092039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.Donor := #[⟨2,8,#[],#[3],5,2,13⟩,⟨3,8,#[],#[],8,0,2⟩,⟨3,9,#[5,4],#[],0,0,0⟩,⟨2,8,#[3],#[],5,2,3⟩,⟨3,8,#[],#[],8,3,32⟩,⟨3,9,#[],#[4],5,1,1⟩,⟨3,8,#[4],#[4],0,0,0⟩,⟨3,9,#[4],#[],5,1,2⟩,⟨2,8,#[3],#[],5,2,15⟩,⟨3,8,#[],#[],8,2,4⟩,⟨3,9,#[],#[4],5,1,9⟩,⟨3,8,#[],#[],8,0,5⟩,⟨3,9,#[4],#[],5,0,6⟩,⟨2,8,#[3],#[],5,2,5⟩,⟨3,9,#[],#[4],5,0,1⟩,⟨3,9,#[4],#[],5,1,1⟩,⟨2,9,#[4],#[],5,2,4⟩,⟨2,8,#[3],#[],5,2,1⟩,⟨3,9,#[4],#[5],0,0,0⟩,⟨3,9,#[4],#[],5,1,4⟩,⟨2,9,#[4],#[],5,2,0⟩,⟨2,8,#[3],#[],5,2,0⟩,⟨3,9,#[4],#[],5,1,13⟩,⟨3,9,#[],#[4],5,0,5⟩,⟨3,9,#[4],#[],5,0,5⟩,⟨2,9,#[4],#[],5,2,5⟩,⟨2,9,#[],#[4],5,2,6⟩,⟨3,10,#[6,4],#[],0,0,0⟩,⟨2,9,#[4],#[],5,2,6⟩,⟨3,10,#[],#[5],5,1,4⟩,⟨3,9,#[5],#[4],0,0,0⟩,⟨3,10,#[5],#[],5,1,2⟩,⟨2,9,#[4],#[],5,2,7⟩,⟨3,10,#[],#[5],5,1,1⟩,⟨3,9,#[],#[4],5,1,2⟩,⟨3,10,#[5],#[],5,0,6⟩,⟨3,10,#[5],#[],5,1,11⟩,⟨3,10,#[],#[5],5,0,5⟩,⟨3,10,#[],#[],10,3,31⟩,⟨3,9,#[],#[4],5,0,6⟩,⟨3,10,#[5],#[],5,0,5⟩,⟨3,9,#[],#[4],5,0,2⟩,⟨4,10,#[],#[],10,1,1⟩,⟨3,10,#[4],#[6],0,0,0⟩,⟨3,10,#[5],#[],5,0,2⟩,⟨3,9,#[4],#[],5,1,11⟩,⟨4,10,#[],#[],10,1,4⟩,⟨3,10,#[4],#[],6,0,3⟩,⟨4,10,#[],#[],10,0,12⟩,⟨3,10,#[],#[5],5,0,1⟩,⟨3,9,#[],#[4],5,1,4⟩,⟨4,10,#[],#[],10,1,16⟩,⟨3,10,#[5],#[],5,1,1⟩,⟨4,10,#[5,5],#[],0,0,0⟩,⟨3,10,#[5],#[],5,1,4⟩,⟨4,10,#[],#[],10,0,5⟩,⟨2,9,#[],#[4],5,2,13⟩,⟨2,10,#[5],#[],5,2,13⟩,⟨2,9,#[],#[4],5,2,1⟩,⟨2,10,#[5],#[],5,2,1⟩,⟨2,9,#[4],#[],5,2,13⟩,⟨2,10,#[5],#[],5,2,0⟩,⟨2,9,#[4],#[],5,2,1⟩,⟨3,10,#[],#[5],5,0,2⟩,⟨3,10,#[6],#[4],0,0,0⟩,⟨2,10,#[],#[5],5,2,2⟩,⟨3,10,#[],#[5],5,1,13⟩,⟨4,10,#[],#[],10,2,11⟩,⟨4,11,#[],#[5],6,0,10⟩,⟨4,10,#[],#[],10,0,13⟩,⟨4,11,#[],#[5],6,0,5⟩]
noncomputable def rows : Array RType := #[⟨13,14,37,109,2,#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[3,3,3,3,3,2,3,3,3,3,3,3,3]⟩,⟨13,15,36,114,2,#[13,14,15,16,17,18,19,20,21,22,23,24,25],#[3,3,2,3,3,3,2,3,3,3,2,3,3]⟩,⟨13,16,38,122,2,#[26,12,27,28,2,29,30,31,32,7,33,34,35],#[3,3,3,3,3,2,3,3,3,3,3,3,3]⟩,⟨13,16,39,123,2,#[32,2,36,7,29,12,33,30,37,34,38,39,35],#[3,3,3,3,3,3,3,3,3,3,3,3,3]⟩,⟨13,16,40,125,2,#[7,40,41,42,43,2,44,45,46,47,10,48,49],#[4,4,3,3,3,4,4,3,3,3,4,4,3]⟩,⟨13,16,41,126,2,#[5,46,40,50,51,52,24,53,54,15,55,42,47],#[4,4,3,4,4,3,4,4,3,4,3,3,4]⟩,⟨13,17,37,126,2,#[56,35,57,58,31,59,60,27,61,62,63,64,65],#[3,3,2,3,3,2,3,3,2,3,2,2,3]⟩,⟨13,17,41,132,2,#[66,29,35,27,29,67,68,33,36,31,33,69,70],#[4,4,4,3,3,3,3,4,4,4,3,3,3]⟩]
noncomputable def row1092039 : RType := rows[0]'(by decide)
noncomputable def key2039 : GridProducerKey2039 RType :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.Row.valid donors F

theorem fastChecked1092039 : RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck donors row1092039=true := by
  decide +kernel

theorem oldValid1092039 : valid2039 row1092039 :=
  RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound donors row1092039 fastChecked1092039

def lookup1092039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=14 ∧ x.r=109 then some ⟨0,by decide⟩ else none

noncomputable def paid1092039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors)
    (fun _ : Fin 1=>row1092039) lookup1092039 (fun _=>oldValid1092039)

#print axioms donors
#print axioms rows
#print axioms fastChecked1092039
#print axioms oldValid1092039
#print axioms paid1092039
end RectangularH3.DotFiniteNarrow2039.FA1314FastPilot1092039
