import FinitePostDPDirectGridShards2039
import SelectedActualFAUniformGridCore2039

/-! SOURCE ONLY. Second import is a FUTURE selected exact uniform physical
    core, not yet accepted. It must contain the exact original scalar+group
    row types and the original physical `grid_of_*_row` theorems. Do NOT
    import the original broad FA package alongside the selected F core. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

abbrev ScalarRow2039 := RectangularH3.FA2039S.ScalarPacketTable2039.Row
abbrev ScalarDonor2039 := RectangularH3.FA2039S.ScalarPacketTable2039.Donor
abbrev GroupDonor2039 := RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Donor

/-- Literal key, including c equal to the executable exact original high
    endpoint, not a guessed integer rank or an arbitrary positive grid. -/
def uniformScalarRowKey2039 (x : RankRow2039) (F : ScalarRow2039) : Bool :=
  decide (F.a=x.a ∧ F.b=x.b ∧ F.r=x.r ∧ F.c=rankHighNumeric2039 x.a x.b x.r)

theorem uniformScalarRow_exactGrid2039 {B : Scope} {x : RankRow2039}
    (T : Array ScalarDonor2039) (F : ScalarRow2039)
    (key : uniformScalarRowKey2039 x F=true) (ok : F.valid T) :
    ExactGridRowCover2039 B x := by
  obtain ⟨ea,eb,er,ec⟩ := of_decide_eq_true key
  have grid := RectangularH3.FA2039S.ScalarPacketTable2039.grid_of_scalar_row T F ok
  intro _guard
  simpa only [ea,eb,er,ec,rankHighNumeric_eq2039] using grid

theorem uniformGroupRow_exactGrid2039 {B : Scope} {x : RankRow2039}
    (T : Array GroupDonor2039) (F : ScalarRow2039)
    (key : uniformScalarRowKey2039 x F=true)
    (ok : RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.valid T F) :
    ExactGridRowCover2039 B x := by
  obtain ⟨ea,eb,er,ec⟩ := of_decide_eq_true key
  have grid := RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.grid_of_group_row T F ok
  intro _guard
  simpa only [ea,eb,er,ec,rankHighNumeric_eq2039] using grid

/-- A caller supplies the separately kernel-verified pure row validator.
    We do not assume that a selected core registers any typeclass instances,
    nor that a numerical proposal, missing row, or false result is proof. -/
def uniformScalarLookupCheck2039 (lookup : RankRow2039 → Option ScalarRow2039)
    (check : ScalarRow2039 → Bool) (x : RankRow2039) : Bool :=
  match lookup x with
  | none => false
  | some F => uniformScalarRowKey2039 x F && check F

theorem uniformScalarLookup_sound2039 {B : Scope} (T : Array ScalarDonor2039)
    (lookup : RankRow2039 → Option ScalarRow2039) (check : ScalarRow2039 → Bool)
    (sound : ∀F,check F=true→F.valid T) :
    ∀x,uniformScalarLookupCheck2039 lookup check x=true→ExactGridRowCover2039 B x := by
  intro x hit
  cases h : lookup x with
  | none => simp [uniformScalarLookupCheck2039,h] at hit
  | some F =>
    simp only [uniformScalarLookupCheck2039,h] at hit
    obtain ⟨key,ok⟩ := (Bool.and_eq_true _ _).mp hit
    exact uniformScalarRow_exactGrid2039 T F key (sound F ok)

theorem uniformGroupLookup_sound2039 {B : Scope} (T : Array GroupDonor2039)
    (lookup : RankRow2039 → Option ScalarRow2039) (check : ScalarRow2039 → Bool)
    (sound : ∀F,check F=true→RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.valid T F) :
    ∀x,uniformScalarLookupCheck2039 lookup check x=true→ExactGridRowCover2039 B x := by
  intro x hit
  cases h : lookup x with
  | none => simp [uniformScalarLookupCheck2039,h] at hit
  | some F =>
    simp only [uniformScalarLookupCheck2039,h] at hit
    obtain ⟨key,ok⟩ := (Bool.and_eq_true _ _).mp hit
    exact uniformGroupRow_exactGrid2039 T F key (sound F ok)

/-- Exact positive union to feed the already accepted width-shard paidSound
    slot. No width is certified until its true local `.all` proof exists. -/
theorem uniformScalarOrGroup_sound2039 {B : Scope}
    (S : Array ScalarDonor2039) (G : Array GroupDonor2039)
    (ls lg : RankRow2039 → Option ScalarRow2039) (cs cg : ScalarRow2039 → Bool)
    (ss : ∀F,cs F=true→F.valid S)
    (sg : ∀F,cg F=true→RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable.Row.valid G F) :
    ∀x,(uniformScalarLookupCheck2039 ls cs x || uniformScalarLookupCheck2039 lg cg x)=true→
      ExactGridRowCover2039 B x := by
  intro x h
  rcases (Bool.or_eq_true _ _).mp h with hs|hg
  · exact uniformScalarLookup_sound2039 S ls cs ss x hs
  · exact uniformGroupLookup_sound2039 G lg cg sg x hg

#print axioms uniformScalarRow_exactGrid2039
#print axioms uniformGroupRow_exactGrid2039
#print axioms uniformScalarLookup_sound2039
#print axioms uniformGroupLookup_sound2039
#print axioms uniformScalarOrGroup_sound2039
end RectangularH3.DotFiniteNarrow2039
