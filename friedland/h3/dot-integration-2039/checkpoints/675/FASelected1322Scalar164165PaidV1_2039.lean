import SelectedActualFAFastAggregateStage0012039
import FinitePostDPGenericGridProducer2039
namespace RectangularH3.DotFiniteNarrow2039.FA1322Scalar1641652039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.Donor := #[⟨3,12,#[5],#[],7,3,8⟩,⟨3,13,#[6],#[],7,3,10⟩,⟨3,12,#[5],#[],7,3,27⟩,⟨4,13,#[7],#[],6,0,14⟩,⟨3,13,#[6],#[],7,3,59⟩,⟨3,12,#[5],#[],7,3,0⟩,⟨3,13,#[6],#[],7,3,2⟩,⟨3,12,#[5],#[],7,3,13⟩,⟨4,13,#[7],#[],6,0,10⟩,⟨3,13,#[6],#[],7,3,25⟩,⟨3,12,#[],#[5],7,3,12⟩,⟨4,13,#[8],#[5],0,0,0⟩,⟨3,13,#[],#[6],7,3,1⟩,⟨3,12,#[5],#[],7,3,59⟩,⟨4,13,#[6],#[],7,1,18⟩,⟨3,13,#[6],#[],7,3,3⟩,⟨3,12,#[5],#[],7,3,25⟩,⟨4,13,#[7],#[],6,1,2⟩,⟨3,13,#[6],#[],7,3,8⟩,⟨3,12,#[5],#[],7,3,10⟩,⟨4,13,#[],#[],13,4,128⟩,⟨3,13,#[6],#[],7,3,0⟩,⟨3,12,#[5],#[],7,3,2⟩,⟨4,13,#[7],#[6],0,0,0⟩,⟨4,13,#[7],#[],6,0,3⟩,⟨3,13,#[6],#[],7,3,11⟩]
noncomputable def rows : Array RType := #[⟨13,22,44,164,2,#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[4,4,3,3,3,4,4,3,3,3,4,4,3]⟩,⟨13,22,45,165,2,#[13,14,15,16,17,18,19,20,21,22,23,24,25],#[4,4,3,4,4,3,4,4,3,4,4,3,4]⟩]
noncomputable def rowAt2039 (i : Fin 2) : RType := rows[i.val]'(by change i.val < 2; omega)
noncomputable def key2039 : GridProducerKey2039 RType := ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.Row.valid donors F
theorem allFastChecked2039 : ∀ i : Fin 2, RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck donors (rowAt2039 i)=true := by decide +kernel
theorem allOldValid2039 : ∀ i : Fin 2, valid2039 (rowAt2039 i) := fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound donors (rowAt2039 i) (allFastChecked2039 i)
def lookup2039 (x : RankRow2039) : Option (Fin 2) :=
  if x.a=13 ∧ x.b=22 ∧ x.r=164 then some ⟨0,by decide⟩ else
  if x.a=13 ∧ x.b=22 ∧ x.r=165 then some ⟨1,by decide⟩ else none
noncomputable def paidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039 (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors) rowAt2039 lookup2039 allOldValid2039
#print axioms donors
#print axioms rows
#print axioms allFastChecked2039
#print axioms allOldValid2039
#print axioms paidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1322Scalar1641652039
