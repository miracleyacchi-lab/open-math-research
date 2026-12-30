import SelectedActualFAFastAggregateStage0012039
import FinitePostDPGenericGridProducer2039
namespace RectangularH3.DotFiniteNarrow2039.FA1322OtherShift1551572039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.Donor := #[⟨1,11,#[3,2,2,2],#[2],0,0,0⟩,⟨2,12,#[3,3,3],#[3],0,0,0⟩,⟨2,12,#[5],#[3],4,0,1⟩,⟨2,12,#[3],#[5],4,0,1⟩,⟨2,12,#[],#[5,3],4,1,1⟩,⟨2,12,#[],#[3,3,3,3],0,0,0⟩,⟨2,12,#[5,3],#[],4,1,1⟩,⟨2,12,#[3,3,3,3],#[],0,0,0⟩,⟨2,12,#[5],#[3],4,0,2⟩,⟨2,12,#[4],#[4],4,0,1⟩,⟨2,12,#[3],#[3,3,3],0,0,0⟩,⟨1,12,#[2],#[2,2,2,2,2],0,0,0⟩,⟨2,12,#[],#[4,3],5,2,7⟩,⟨2,12,#[],#[5,3],4,0,2⟩,⟨2,12,#[5],#[4,3],0,0,0⟩,⟨2,12,#[5,3],#[],4,0,1⟩,⟨2,12,#[4,3],#[5],0,0,0⟩,⟨3,12,#[5],#[],7,1,11⟩,⟨3,13,#[],#[4,4],5,1,2⟩]
noncomputable def rows : Array RType := #[⟨13,22,39,155,7,#[0,1,2,3,4,5,6,7,6,8,9,10,11],#[2,2,2,2,2,2,2,1,2,2,2,2,2]⟩,⟨13,22,40,157,6,#[12,13,14,8,15,7,13,5,13,3,16,17,18],#[2,2,2,2,3,3,3,2,2,2,2,2,2]⟩]
noncomputable def rowAt2039 (i : Fin 2) : RType := rows[i.val]'(by change i.val < 2; omega)
noncomputable def key2039 : GridProducerKey2039 RType := ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.Row.valid donors F
theorem allFastChecked2039 : ∀ i : Fin 2, RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck donors (rowAt2039 i)=true := by decide +kernel
theorem allOldValid2039 : ∀ i : Fin 2, valid2039 (rowAt2039 i) := fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound donors (rowAt2039 i) (allFastChecked2039 i)
def lookup2039 (x : RankRow2039) : Option (Fin 2) :=
  if x.a=13 ∧ x.b=22 ∧ x.r=155 then some ⟨0,by decide⟩ else
  if x.a=13 ∧ x.b=22 ∧ x.r=157 then some ⟨1,by decide⟩ else none
noncomputable def paidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039 (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors) rowAt2039 lookup2039 allOldValid2039
#print axioms donors
#print axioms rows
#print axioms allFastChecked2039
#print axioms allOldValid2039
#print axioms paidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1322OtherShift1551572039
