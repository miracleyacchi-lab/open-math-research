import SelectedActualFAUniformStage0052039
import FinitePostDPGenericGridProducer2039

/-! SOURCE ONLY until all five exact selected stages are accepted. Original
same-row all_valid proofs are reused, never re-decided. Exact original
Inhabited Row instance FQN was found in the actual raw graph; no guessed
instance registration or original physical full import. No true residual
membership is asserted. -/
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

abbrev FAAcceptedScalarRow2039 := RectangularH3.FA2039S.ScalarPacketTable2039.Row
noncomputable local instance : Inhabited FAAcceptedScalarRow2039 :=
  RectangularH3.FA2039S.ScalarPacketTable2039.instInhabitedRow

noncomputable def faAcceptedScalarKey2039 : GridProducerKey2039 FAAcceptedScalarRow2039 :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,
   RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,
   RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,
   RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩

noncomputable def faFirstScalarRowAt2039 (i : Fin 1) : FAAcceptedScalarRow2039 :=
  FAScalarBool1451Rows0000N0012039.rows[i.val]!

noncomputable def faFirstScalarValid2039 (F : FAAcceptedScalarRow2039) : Prop :=
  RectangularH3.FA2039S.ScalarPacketTable2039.Row.valid
    FAScalarBool1451Rows0000N0012039.donors F

theorem faFirstScalarAllValid2039 : ∀ i : Fin 1, faFirstScalarValid2039 (faFirstScalarRowAt2039 i) :=
  FAScalarBool1451Rows0000N0012039.all_valid

def faFirstScalarLookup2039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=13 ∧ x.r=101 then some ⟨0,by decide⟩ else none

noncomputable def faFirstScalarPaidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 faAcceptedScalarKey2039 faFirstScalarValid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row
      FAScalarBool1451Rows0000N0012039.donors)
    faFirstScalarRowAt2039 faFirstScalarLookup2039 faFirstScalarAllValid2039

noncomputable def faFirstGroupRowAt2039 (i : Fin 1) : FAAcceptedScalarRow2039 :=
  FAScalarBool329Rows0000N0012039.rows[i.val]!

noncomputable def faFirstGroupValid2039 (F : FAAcceptedScalarRow2039) : Prop :=
  RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.valid
    FAScalarBool329Rows0000N0012039.donors F

theorem faFirstGroupAllValid2039 : ∀ i : Fin 1, faFirstGroupValid2039 (faFirstGroupRowAt2039 i) :=
  FAScalarBool329Rows0000N0012039.all_valid

def faFirstGroupLookup2039 (x : RankRow2039) : Option (Fin 1) :=
  if x.a=13 ∧ x.b=14 ∧ x.r=101 then some ⟨0,by decide⟩ else none

noncomputable def faFirstGroupPaidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 faAcceptedScalarKey2039 faFirstGroupValid2039
    (RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.grid_of_group_row
      FAScalarBool329Rows0000N0012039.donors)
    faFirstGroupRowAt2039 faFirstGroupLookup2039 faFirstGroupAllValid2039

/-- Only literal key lookup and original cHigh equality are computed here;
the actual original `all_valid` proofs are not evaluated again. No claim
that the original seven guard conditions actually hold at either row. -/
theorem faFirstScalarExactGridCover2039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,101⟩ :=
  faFirstScalarPaidRecord2039.sound _ (by decide +kernel)

theorem faFirstGroupExactGridCover2039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,14,101⟩ :=
  faFirstGroupPaidRecord2039.sound _ (by decide +kernel)

#print axioms faFirstScalarAllValid2039
#print axioms faFirstScalarPaidRecord2039
#print axioms faFirstGroupAllValid2039
#print axioms faFirstGroupPaidRecord2039
#print axioms faFirstScalarExactGridCover2039
#print axioms faFirstGroupExactGridCover2039
end RectangularH3.DotFiniteNarrow2039
