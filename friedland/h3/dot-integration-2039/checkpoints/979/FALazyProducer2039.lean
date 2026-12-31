import SelectedActualFAFastAggregateStage0012039
import SelectedActualFADirectFastDeltaStage0012039
import SelectedActualFAColorDeltaStage0012039
import FinitePostDPGenericGridProducer2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.FA2039S.ScalarPacketTable2039

abbrev FALazyRow2039 := RectangularH3.FA2039S.ScalarPacketTable2039.Row
abbrev FALazyDirect2039 := FALazyRow2039 × DirectTable.InverseSeats

def faLazyRowKey2039 : GridProducerKey2039 FALazyRow2039 :=
  ⟨RectangularH3.FA2039S.ScalarPacketTable2039.Row.a,
   RectangularH3.FA2039S.ScalarPacketTable2039.Row.b,
   RectangularH3.FA2039S.ScalarPacketTable2039.Row.c,
   RectangularH3.FA2039S.ScalarPacketTable2039.Row.r⟩

def faLazyDirectKey2039 : GridProducerKey2039 FALazyDirect2039 :=
  ⟨fun F=>F.1.a,fun F=>F.1.b,fun F=>F.1.c,fun F=>F.1.r⟩

/-- The sparse integer slots are only suggestions for a row index.
The actual producer key/soundness theorem performs ALL exact checks. -/
def faLazyIndex2039 (a : Nat) (slots : Array (Array Nat))
    (x : RankRow2039) : Option Nat :=
  if x.a=a ∧ a≤x.b ∧ rowRankLow2039 x.a x.b≤x.r then do
    let byRank ← slots[x.b-a]?
    let v ← byRank[x.r-rowRankLow2039 x.a x.b]?
    if v=0 then none else some (v-1)
  else none

def faLazyLookup2039 (a : Nat) (slots : Array (Array Nat))
    (rows : Array FALazyRow2039) (x : RankRow2039) : Option FALazyRow2039 := do
  let i ← faLazyIndex2039 a slots x
  rows[i]?

def faLazyDirectLookup2039 (a : Nat) (slots : Array (Array Nat))
    (rows : Array FALazyRow2039) (inv : Array DirectTable.InverseSeats)
    (x : RankRow2039) : Option FALazyDirect2039 := do
  let i ← faLazyIndex2039 a slots x
  let F ← rows[i]?
  let V ← inv[i]?
  some (F,V)

/-- No precomputed all_valid. A failed literal check pays nothing. -/
noncomputable def faLazyScalarPaid2039
    (T : Array RectangularH3.FA2039S.ScalarPacketTable2039.Donor)
    (lookup : RankRow2039 → Option FALazyRow2039) : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerLookupPaidRecord2039 faLazyRowKey2039
    (fun F=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.valid T F)
    (RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row T) lookup
    (fun F=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck T F)
    (fun F=>RectangularH3.FA2039S.ScalarPacketTable2039.Row.fastCheck_sound T F)

noncomputable def faLazyGroupPaid2039 (T : Array GroupTable.Donor)
    (lookup : RankRow2039 → Option FALazyRow2039) : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerLookupPaidRecord2039 faLazyRowKey2039
    (fun F=>GroupTable.Row.valid T F) (GroupTable.grid_of_group_row T) lookup
    (fun F=>GroupTable.Row.fastCheck T F) (fun F=>GroupTable.Row.fastCheck_sound T F)

noncomputable def faLazyDirectPaid2039 (T : Array DirectTable.Donor)
    (lookup : RankRow2039 → Option FALazyDirect2039) : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerLookupPaidRecord2039 faLazyDirectKey2039
    (fun F=>DirectTable.Row.valid T F.1)
    (fun F=>DirectTable.grid_of_direct_row T F.1) lookup
    (fun F=>DirectTable.Row.fastCheck T F.1 F.2)
    (fun F=>DirectTable.Row.fastCheck_sound T F.1 F.2)

noncomputable def faLazyColorPaid2039 (T : Array ColorTable.Donor)
    (lookup : RankRow2039 → Option FALazyRow2039) : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerLookupPaidRecord2039 faLazyRowKey2039
    (fun F=>ColorTable.Row.valid T F) (ColorTable.grid_of_color_row T) lookup
    (fun F=>ColorTable.Row.check T F) (fun F=>ColorTable.Row.check_sound T F)

def faLazyDP2039 (a : Nat) (slots : Array (Array (Nat × Nat))) :
    ExecutableDPWitness2039 := fun x =>
  if x.a=a ∧ a≤x.b ∧ rowRankLow2039 x.a x.b≤x.r then do
    let byRank ← slots[x.b-a]?
    let w ← byRank[x.r-rowRankLow2039 x.a x.b]?
    if w.1=0 then none else some w
  else none

#print axioms faLazyScalarPaid2039
#print axioms faLazyGroupPaid2039
#print axioms faLazyDirectPaid2039
#print axioms faLazyColorPaid2039
#print axioms faLazyDP2039
end RectangularH3.DotFiniteNarrow2039
