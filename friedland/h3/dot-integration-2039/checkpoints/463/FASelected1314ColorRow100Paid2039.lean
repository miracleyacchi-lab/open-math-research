import SelectedActualFAColorDeltaStage0012039
import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY exact previously unseen ColorSixProbe index0 row (13,14,30,100),
9 original literal donor records including arbitrary color words. Original
candidate arrays unchanged. Once exact selected color producer/checker actual,
check ONLY this previously unseen row and consume SAME original Row.valid to
actual GridSpan. Conditional literal key and original guards, no width proof. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1314Color1002039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable.Donor := #[⟨1,7,#[⟨2,2,0,#[1]⟩,⟨2,2,0,#[1]⟩,⟨3,3,0,#[2]⟩]⟩,⟨2,8,#[⟨4,4,0,#[0,0]⟩,⟨4,4,0,#[0,2]⟩]⟩,⟨1,8,#[⟨3,3,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨3,3,0,#[2]⟩]⟩,⟨2,8,#[⟨5,5,0,#[0,0]⟩,⟨3,3,0,#[0,0]⟩]⟩,⟨1,7,#[⟨3,3,0,#[0]⟩,⟨2,2,0,#[1]⟩,⟨2,2,0,#[1]⟩]⟩,⟨1,8,#[⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩]⟩,⟨2,8,#[⟨5,5,0,#[1,1]⟩,⟨3,3,0,#[1,1]⟩]⟩,⟨2,8,#[⟨3,3,0,#[1,1]⟩,⟨5,3,2,#[0,1,0,2]⟩]⟩,⟨1,8,#[⟨2,2,0,#[1]⟩,⟨2,2,0,#[2]⟩,⟨2,2,0,#[2]⟩,⟨2,2,0,#[2]⟩]⟩]
noncomputable def rows : Array RType := #[⟨13,14,30,100,2,#[0,1,2,0,3,2,4,3,5,4,6,7,8],#[2,2,2,2,1,2,2,1,1,2,1,1,1]⟩]
noncomputable def row1002039 : RType := rows[0]'(by decide)
noncomputable def key2039 : GridProducerKey2039 RType :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable.Row.valid donors F

theorem checked1002039 : RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable.Row.check donors row1002039=true := by
  decide +kernel

theorem oldValid1002039 : valid2039 row1002039 :=
  RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable.Row.check_sound donors row1002039 checked1002039

def lookup1002039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=14 ∧ x.r=100 then some ⟨0,by decide⟩ else none

noncomputable def paid1002039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable.grid_of_color_row donors)
    (fun _ : Fin 1=>row1002039) lookup1002039 (fun _=>oldValid1002039)

#print axioms donors
#print axioms rows
#print axioms checked1002039
#print axioms oldValid1002039
#print axioms paid1002039
end RectangularH3.DotFiniteNarrow2039.FA1314Color1002039
