import SelectedActualFADirectFastDeltaStage0012039
import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY exact previously unseen original Direct809 source indices
[3]. Frozen original donor values unchanged with exact index remapping;
per-owner inverse arrays are deterministic encodings of original seat arrays,
same encoding as actual accepted r105 pilot. No old Row.check or r105 check.
Only the new fastCheck kernel proof (if accepted) can validate new rows. -/
namespace RectangularH3.DotFiniteNarrow2039.FA1313DirectFast106108Batch022039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Donor := #[⟨3,8,#[⟨8,5,3,0,#[9,10,11,12,13,14,15,16],#[0,0,0,0,0,0,0,0]⟩]⟩,⟨3,8,#[⟨8,5,3,3,#[6,7,3,4,5,0,1,2],#[8,9,10,11,12,13,14,15]⟩]⟩,⟨4,8,#[⟨8,5,3,1,#[7,3,4,5,6,0,1,2],#[0,1,2,3,4,5,6,7]⟩]⟩,⟨4,9,#[⟨9,5,4,4,#[8,9,16,14,15,10,11,12,13],#[11,12,8,9,10,13,14,15,16]⟩]⟩,⟨3,8,#[⟨8,5,3,30,#[0,1,2,3,4,6,7,5],#[15,10,11,12,13,8,9,14]⟩]⟩,⟨4,8,#[⟨8,5,3,5,#[7,3,6,4,5,0,1,2],#[0,4,1,2,3,5,6,7]⟩]⟩,⟨4,9,#[⟨9,6,3,12,#[8,9,13,14,15,16,10,11,12],#[4,5,0,1,2,3,6,7,8]⟩]⟩,⟨3,8,#[⟨8,5,3,15,#[11,12,13,14,15,16,9,10],#[8,9,10,11,12,13,14,15]⟩]⟩,⟨4,8,#[⟨8,5,3,11,#[6,7,3,4,5,0,1,2],#[0,1,4,2,3,5,6,7]⟩]⟩,⟨4,9,#[⟨9,6,3,6,#[8,15,16,12,13,14,9,10,11],#[5,0,1,2,3,4,6,7,8]⟩]⟩,⟨3,8,#[⟨8,5,3,63,#[0,0,0,0,0,0,0,0],#[8,9,10,11,12,13,14,15]⟩]⟩,⟨4,8,#[⟨8,5,3,15,#[3,4,5,6,7,0,1,2],#[0,1,2,3,4,5,6,7]⟩]⟩,⟨4,9,#[⟨9,5,4,11,#[15,16,12,13,14,8,9,10,11],#[0,1,4,2,3,5,6,7,8]⟩]⟩]
noncomputable def rows : Array RType := #[⟨13,13,42,108,2,#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[4,4,4,3,4,4,3,4,4,2,4,4,3]⟩]
noncomputable def inverses : Array RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.InverseSeats := #[⟨#[#[#[8,8,8,8,8,8,8,8,8,0,1,2,3,4,5,6,7]],#[#[5,6,7,2,3,4,0,1]],#[#[5,6,7,1,2,3,4,0]],#[#[9,9,9,9,9,9,9,9,0,1,5,6,7,8,3,4,2]],#[#[0,1,2,3,4,7,5,6]],#[#[5,6,7,1,3,4,2,0]],#[#[9,9,9,9,9,9,9,9,0,1,6,7,8,2,3,4,5]],#[#[8,8,8,8,8,8,8,8,8,6,7,0,1,2,3,4,5]],#[#[5,6,7,2,3,4,0,1]],#[#[9,9,9,9,9,9,9,9,0,6,7,8,3,4,5,1,2]],#[#[7]],#[#[5,6,7,0,1,2,3,4]],#[#[9,9,9,9,9,9,9,9,5,6,7,8,2,3,4,0,1]]],#[#[#[7]],#[#[8,8,8,8,8,8,8,8,0,1,2,3,4,5,6,7]],#[#[0,1,2,3,4,5,6,7]],#[#[9,9,9,9,9,9,9,9,2,3,4,0,1,5,6,7,8]],#[#[8,8,8,8,8,8,8,8,5,6,1,2,3,4,7,0]],#[#[0,2,3,4,1,5,6,7]],#[#[2,3,4,5,0,1,6,7,8]],#[#[8,8,8,8,8,8,8,8,0,1,2,3,4,5,6,7]],#[#[0,1,3,4,2,5,6,7]],#[#[1,2,3,4,5,0,6,7,8]],#[#[8,8,8,8,8,8,8,8,0,1,2,3,4,5,6,7]],#[#[0,1,2,3,4,5,6,7]],#[#[0,1,3,4,2,5,6,7,8]]]⟩]
noncomputable def rowAt2039 (i : Fin 1) : RType := rows[i.val]'(by change i.val < 1; omega)
noncomputable def inverseAt2039 (i : Fin 1) : RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.InverseSeats := inverses[i.val]'(by change i.val < 1; omega)
noncomputable def key2039 : GridProducerKey2039 RType :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.valid donors F

theorem allFastChecked2039 : ∀ i : Fin 1, RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.fastCheck donors (rowAt2039 i) (inverseAt2039 i)=true := by
  decide +kernel

theorem allOldValid2039 : ∀ i : Fin 1, valid2039 (rowAt2039 i) :=
  fun i=>RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.Row.fastCheck_sound donors (rowAt2039 i) (inverseAt2039 i) (allFastChecked2039 i)

def lookup2039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=13 ∧ x.r=108 then some ⟨0,by decide⟩ else
  none

noncomputable def paidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable.grid_of_direct_row donors)
    rowAt2039 lookup2039 allOldValid2039

#print axioms donors
#print axioms rows
#print axioms inverses
#print axioms allFastChecked2039
#print axioms allOldValid2039
#print axioms paidRecord2039
end RectangularH3.DotFiniteNarrow2039.FA1313DirectFast106108Batch022039
