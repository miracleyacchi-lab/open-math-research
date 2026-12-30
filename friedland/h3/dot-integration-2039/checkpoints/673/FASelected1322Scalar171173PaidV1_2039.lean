import SelectedActualFAFastAggregateStage0012039
import FinitePostDPGenericGridProducer2039
namespace RectangularH3.DotFiniteNarrow2039.FA1322Scalar1711732039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.Donor := #[⟨4,13,#[5],#[8],0,0,0⟩,⟨4,13,#[7],#[],6,0,7⟩,⟨4,13,#[7],#[],6,0,10⟩,⟨4,13,#[8,5],#[],0,0,0⟩,⟨4,13,#[7],#[],6,0,11⟩,⟨5,13,#[7],#[6],0,0,0⟩,⟨5,14,#[],#[7],7,1,16⟩,⟨4,13,#[6],#[],7,2,55⟩,⟨4,13,#[7],#[],6,0,3⟩,⟨4,13,#[7],#[],6,0,4⟩,⟨4,13,#[7],#[6],0,0,0⟩,⟨5,13,#[6],#[7],0,0,0⟩,⟨5,14,#[],#[7],7,0,4⟩,⟨4,13,#[7],#[],6,0,1⟩,⟨5,13,#[6],#[],7,0,2⟩,⟨5,14,#[7],#[],7,0,8⟩,⟨4,13,#[7],#[],6,0,14⟩,⟨5,13,#[6],#[],7,0,10⟩,⟨5,14,#[7],#[],7,0,1⟩,⟨4,13,#[8],#[5],0,0,0⟩,⟨5,13,#[6],#[],7,0,3⟩,⟨5,14,#[7],#[],7,0,6⟩,⟨4,13,#[6],#[],7,1,23⟩,⟨5,13,#[6],#[],7,0,11⟩,⟨5,14,#[7],#[],7,0,14⟩]
noncomputable def rows : Array RType := #[⟨13,22,49,171,2,#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[5,5,5,4,4,4,4,5,5,5,4,4,4]⟩,⟨13,22,50,173,2,#[3,13,14,15,16,17,18,19,20,21,22,23,24],#[5,5,5,4,5,5,5,5,5,5,5,5,5]⟩]
noncomputable def rowAt2039 (i : Fin 2) : RType := rows[i.val]'(by change i.val < 2; omega)
noncomputable def key2039 : GridProducerKey2039 RType := ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.Row.valid donors F
theorem allFastChecked2039 : ∀ i : Fin 2, RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck donors (rowAt2039 i)=true := by decide +kernel
theorem allOldValid2039 : ∀ i : Fin 2, valid2039 (rowAt2039 i) := fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound donors (rowAt2039 i) (allFastChecked2039 i)
def lookup2039 (x : RankRow2039) : Option (Fin 2) :=
  if x.a=13 ∧ x.b=22 ∧ x.r=171 then some ⟨0,by decide⟩ else
  if x.a=13 ∧ x.b=22 ∧ x.r=173 then some ⟨1,by decide⟩ else none
noncomputable def paidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039 (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors) rowAt2039 lookup2039 allOldValid2039
#print axioms donors
#print axioms rows
#print axioms allFastChecked2039
#print axioms allOldValid2039
#print axioms paidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1322Scalar1711732039
