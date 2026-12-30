import SelectedActualFAFastAggregateStage0012039
import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY exact previously unseen frozen OtherShift869 source indices
[0, 1]. Literal data from existing exact source decoder, original arbitrary
cyclic s and group values unchanged. Same old scalar Row.valid via actual
selected fast aggregate soundness. No old Row.check, no geometry reproof,
no width or true residual membership claim. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1313OtherShift100102103Batch012039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.Donor := #[⟨2,7,#[],#[],7,2,7⟩,⟨3,8,#[],#[],8,1,8⟩,⟨2,8,#[4],#[],4,0,1⟩,⟨2,7,#[],#[3],4,0,2⟩,⟨3,8,#[4,4],#[],0,0,0⟩,⟨2,8,#[4],#[],4,1,2⟩,⟨2,7,#[4],#[3],0,0,0⟩,⟨3,8,#[],#[],8,1,11⟩,⟨2,7,#[3],#[],4,1,2⟩,⟨3,8,#[],#[],8,0,5⟩,⟨3,8,#[],#[],8,1,2⟩,⟨2,8,#[],#[3],5,1,2⟩,⟨2,7,#[3],#[],4,0,2⟩,⟨3,8,#[],#[],8,3,22⟩,⟨3,8,#[],#[],8,0,3⟩,⟨2,8,#[4],#[],4,0,2⟩,⟨2,7,#[4,3],#[],0,0,0⟩,⟨3,8,#[],#[],8,0,6⟩,⟨3,8,#[],#[],8,1,7⟩,⟨3,8,#[],#[],8,2,4⟩,⟨2,8,#[5],#[3],0,0,0⟩]
noncomputable def rows : Array RType := #[⟨13,13,34,100,5,#[0,1,2,3,4,5,6,7,5,8,9,10,11],#[3,2,3,3,3,2,3,3,2,3,2,2,3]⟩,⟨13,13,36,102,3,#[12,13,14,4,1,15,16,10,17,18,19,10,20],#[3,3,3,2,3,3,3,3,3,2,3,3,3]⟩]
noncomputable def rowAt2039 (i : Fin 2) : RType := rows[i.val]'(by change i.val < 2; omega)
noncomputable def key2039 : GridProducerKey2039 RType :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.Row.valid donors F

theorem allFastChecked2039 : ∀ i : Fin 2, RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck donors (rowAt2039 i)=true := by
  decide +kernel

theorem allOldValid2039 : ∀ i : Fin 2, valid2039 (rowAt2039 i) :=
  fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound donors (rowAt2039 i) (allFastChecked2039 i)

def lookup2039 (x : RankRow2039) : Option (Fin 2) :=
  if x.a=13 ∧ x.b=13 ∧ x.r=100 then some ⟨0,by decide⟩ else
  if x.a=13 ∧ x.b=13 ∧ x.r=102 then some ⟨1,by decide⟩ else
  none

noncomputable def paidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row donors)
    rowAt2039 lookup2039 allOldValid2039

#print axioms donors
#print axioms rows
#print axioms allFastChecked2039
#print axioms allOldValid2039
#print axioms paidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1313OtherShift100102103Batch012039
