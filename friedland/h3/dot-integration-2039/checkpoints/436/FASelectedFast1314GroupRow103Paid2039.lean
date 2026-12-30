import SelectedActualFAFastAggregateStage0012039
import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY exact frozen Group329 index1 row (13,14,32,103), 12 original
remapped donor records. Exact fast GroupTable aggregate checker soundness selected, yields SAME old
GroupTable.Row.valid, actual original physical producer. One previously unseen
row, no old checker evaluation or prior proof replay. Source only, no guard
membership assumed or width .all. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1314FastGroup1032039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Donor := #[⟨1,7,#[⟨3,3,0,0,0,0⟩,⟨2,2,0,0,0,0⟩,⟨2,2,0,0,0,0⟩]⟩,⟨2,8,#[⟨4,4,0,0,0,0⟩,⟨4,4,0,2,0,1⟩]⟩,⟨2,8,#[⟨3,3,0,0,0,0⟩,⟨5,4,1,5,0,1⟩]⟩,⟨2,8,#[⟨3,3,0,0,0,0⟩,⟨5,5,0,0,1,1⟩]⟩,⟨2,8,#[⟨5,3,2,8,1,2⟩,⟨3,3,0,1,0,1⟩]⟩,⟨2,8,#[⟨4,4,0,0,1,1⟩,⟨4,3,1,1,1,2⟩]⟩,⟨2,8,#[⟨4,4,0,0,1,1⟩,⟨4,4,0,0,2,2⟩]⟩,⟨2,8,#[⟨4,4,0,0,2,2⟩,⟨4,4,0,2,1,2⟩]⟩,⟨2,8,#[⟨4,4,0,0,2,2⟩,⟨4,3,1,3,1,2⟩]⟩,⟨2,8,#[⟨5,5,0,0,1,1⟩,⟨3,3,0,0,1,1⟩]⟩,⟨2,8,#[⟨4,4,0,0,1,1⟩,⟨4,3,1,1,0,1⟩]⟩,⟨1,8,#[⟨2,2,0,0,0,0⟩,⟨2,2,0,0,1,1⟩,⟨2,2,0,0,1,1⟩,⟨2,2,0,0,1,1⟩]⟩]
noncomputable def rows : Array RType := #[⟨13,14,32,103,3,#[0,1,2,3,4,5,6,7,8,9,10,3,11],#[2,2,2,1,2,2,2,2,2,2,2,2,2]⟩]
noncomputable def row1032039 : RType := rows[0]'(by decide)
noncomputable def key2039 : GridProducerKey2039 RType :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.valid donors F

theorem fastChecked1032039 : RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.fastCheck donors row1032039=true := by
  decide +kernel

theorem oldValid1032039 : valid2039 row1032039 :=
  RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.fastCheck_sound donors row1032039 fastChecked1032039

def lookup1032039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=14 ∧ x.r=103 then some ⟨0,by decide⟩ else none

noncomputable def paid1032039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.grid_of_group_row donors)
    (fun _ : Fin 1=>row1032039) lookup1032039 (fun _=>oldValid1032039)

#print axioms donors
#print axioms rows
#print axioms fastChecked1032039
#print axioms oldValid1032039
#print axioms paid1032039
end RectangularH3.DotFiniteNarrow2039.FA1314FastGroup1032039
