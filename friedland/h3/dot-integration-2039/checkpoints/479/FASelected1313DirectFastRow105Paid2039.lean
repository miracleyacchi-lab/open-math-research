import SelectedActualFADirectFastDeltaStage0012039
import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY exact previously unseen Direct809 index0 (13,13,39,105),
13 original donor records and exact original inverse encoding. Old quadratic
Row.check is NOT evaluated. After actual selected DirectFastV2 sound proof,
check only this row via new fastCheck, prove SAME original Row.valid, and
consume actual original DirectTable.grid_of_direct_row. No width proof. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1313DirectFast1052039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Donor := #[⟨3,8,#[⟨8,5,3,31,#[10,11,12,13,14,15,16,9],#[0,1,2,3,4,5,6,7]⟩]⟩,⟨3,8,#[⟨8,5,3,15,#[10,11,12,13,14,15,8,9],#[0,1,2,3,4,5,6,7]⟩]⟩,⟨3,8,#[⟨8,5,3,30,#[8,9,10,11,12,14,15,13],#[7,2,3,4,5,0,1,6]⟩]⟩,⟨3,8,#[⟨8,5,3,3,#[14,15,11,12,13,8,9,10],#[0,1,2,3,4,5,6,7]⟩]⟩,⟨3,8,#[⟨8,5,3,6,#[8,12,13,14,15,9,10,11],#[12,8,9,10,11,13,14,15]⟩]⟩,⟨3,8,#[⟨8,5,3,36,#[0,1,4,5,6,2,3,7],#[12,13,8,9,10,14,15,11]⟩]⟩,⟨3,8,#[⟨8,5,3,0,#[0,1,2,3,4,5,6,7],#[0,0,0,0,0,0,0,0]⟩]⟩,⟨3,8,#[⟨8,6,2,15,#[1,2,3,4,5,6,7,0],#[0,1,2,3,4,5,6,7]⟩]⟩,⟨3,8,#[⟨8,5,3,31,#[9,10,11,12,13,14,15,8],#[0,1,2,3,4,5,6,7]⟩]⟩,⟨3,8,#[⟨8,5,3,55,#[11,12,13,14,15,8,9,10],#[0,1,2,3,4,7,5,6]⟩]⟩,⟨3,8,#[⟨8,5,3,7,#[11,12,13,14,15,8,9,10],#[8,9,10,11,12,13,14,15]⟩]⟩,⟨4,8,#[⟨8,6,2,11,#[6,7,2,3,4,5,0,1],#[0,1,5,2,3,4,6,7]⟩]⟩,⟨4,9,#[⟨9,5,4,31,#[11,12,13,14,15,16,8,9,10],#[0,1,2,3,4,5,6,7,8]⟩]⟩]
noncomputable def rows : Array RType := #[⟨13,13,39,105,5,#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[3,3,3,4,4,4,3,3,3,3,3,3,2]⟩]
noncomputable def inverse : RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.InverseSeats := ⟨#[#[#[8,8,8,8,8,8,8,8,8,7,0,1,2,3,4,5,6]],#[#[8,8,8,8,8,8,8,8,6,7,0,1,2,3,4,5]],#[#[8,8,8,8,8,8,8,8,0,1,2,3,4,7,5,6]],#[#[8,8,8,8,8,8,8,8,5,6,7,2,3,4,0,1]],#[#[8,8,8,8,8,8,8,8,0,5,6,7,1,2,3,4]],#[#[0,1,5,6,2,3,4,7]],#[#[0,1,2,3,4,5,6,7]],#[#[7,0,1,2,3,4,5,6]],#[#[8,8,8,8,8,8,8,8,7,0,1,2,3,4,5,6]],#[#[8,8,8,8,8,8,8,8,5,6,7,0,1,2,3,4]],#[#[8,8,8,8,8,8,8,8,5,6,7,0,1,2,3,4]],#[#[6,7,2,3,4,5,0,1]],#[#[9,9,9,9,9,9,9,9,6,7,8,0,1,2,3,4,5]]],#[#[#[0,1,2,3,4,5,6,7]],#[#[0,1,2,3,4,5,6,7]],#[#[5,6,1,2,3,4,7,0]],#[#[0,1,2,3,4,5,6,7]],#[#[8,8,8,8,8,8,8,8,1,2,3,4,0,5,6,7]],#[#[8,8,8,8,8,8,8,8,2,3,4,7,0,1,5,6]],#[#[7]],#[#[0,1,2,3,4,5,6,7]],#[#[0,1,2,3,4,5,6,7]],#[#[0,1,2,3,4,6,7,5]],#[#[8,8,8,8,8,8,8,8,0,1,2,3,4,5,6,7]],#[#[0,1,3,4,5,2,6,7]],#[#[0,1,2,3,4,5,6,7,8]]]⟩
noncomputable def row1052039 : RType := rows[0]'(by decide)
noncomputable def key2039 : GridProducerKey2039 RType :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.valid donors F

theorem fastChecked1052039 : RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.fastCheck donors row1052039 inverse=true := by
  decide +kernel

theorem oldValid1052039 : valid2039 row1052039 :=
  RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.fastCheck_sound donors row1052039 inverse fastChecked1052039

def lookup1052039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=13 ∧ x.r=105 then some ⟨0,by decide⟩ else none

noncomputable def paid1052039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.grid_of_direct_row donors)
    (fun _ : Fin 1=>row1052039) lookup1052039 (fun _=>oldValid1052039)

#print axioms donors
#print axioms rows
#print axioms inverse
#print axioms fastChecked1052039
#print axioms oldValid1052039
#print axioms paid1052039
end RectangularH3.DotFiniteNarrow2039.FA1313DirectFast1052039
