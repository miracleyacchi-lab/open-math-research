# FA lazy original-producer paid records and exact width dispatch (source only)

No Lean, rank evaluation, proof closure or actual remainder count has been performed. This source reduces checking to the existing actual sound arithmetic producers and the original Box193 guard. The old numeric candidate lists never establish membership, rank, or validity. Use only after parent-approved strict/K/type/type K. The original PostDPFA2039 predicate remains unchanged.

## FALazyProducer2039.lean
~~~lean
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
~~~

The direct schema intentionally uses Row × InverseSeats, keeping exactly the true inverse-seat check on the same physical donor data. Its valid predicate is the original DirectTable.Row.valid on the Row, as existing actual W1322 DirectPaid did. No conflation with scalar or group donors. Four separate actual checker soundness theorems are applied through the accepted generic lookup producer.

## FALazyWidthDispatch2039.lean
~~~lean
import FinitePostDPRankBandProof2039
import FinitePostDPGridPaidChecksOr2039
import FBFAFormerOldPrefix2039
import FBFAWidthProofMetadata2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Preserve prior actual rank intervals as executable metadata;
never repeat their arithmetic or geometry. -/
noncomputable def faPriorBandPaid2039 (a b : Nat) (p : RankBandProof2039 PostDPFA2039 a b) :
    GridPaidSoundChecker2039 PostDPFA2039 :=
  ⟨fun x=>decide (x.a=a ∧ x.b=b ∧ p.lo≤x.r ∧ x.r≤p.hi),by
    intro x hit
    rcases x with ⟨a',b',r⟩
    have h : a'=a ∧ b'=b ∧ p.lo≤r ∧ r≤p.hi := of_decide_eq_true hit
    obtain ⟨ea,eb,lo,hi⟩:=h
    subst a'
    subst b'
    exact p.cover r lo hi⟩

noncomputable def faPriorWidthPaid2039 (p : WidthBoxProof2039 PostDPFA2039) :
    GridPaidSoundChecker2039 PostDPFA2039 :=
  ⟨fun x=>decide (x.a=p.a ∧ x.b=p.b),by
    intro x hit guard
    have h : x.a=p.a ∧ x.b=p.b := of_decide_eq_true hit
    exact p.proof x.a x.b x.r ⟨guard.1,h.1,h.2⟩ guard.2.1
      guard.2.2.1 guard.2.2.2.1 guard.2.2.2.2.1 guard.2.2.2.2.2.1
      guard.2.2.2.2.2.2⟩

structure FALazyChecks2039 where
  known : List (GridPaidSoundChecker2039 PostDPFA2039)
  moreOld : List (OldSoundChecker2039 PostDPFA2039)
  paid : List (GridPaidSoundChecker2039 PostDPFA2039)
  dp : ExecutableDPWitness2039

/-- Previously actual bands, width proofs and paid keys checked FIRST.
The original row logic and exact seven guards are untouched on new rows. -/
def faLazyRowCheck2039 (C : FALazyChecks2039) (x : RankRow2039) : Bool :=
  gridPaidChecksOr2039 C.known x ||
    rankBandRowCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 C.moreOld)
      (gridPaidChecksOr2039 C.paid) C.dp x

theorem faLazyRowSound2039 (C : FALazyChecks2039) (x : RankRow2039)
    (hit : faLazyRowCheck2039 C x=true) : ExactGridRowCover2039 PostDPFA2039 x := by
  unfold faLazyRowCheck2039 at hit
  rcases (Bool.or_eq_true _ _).mp hit with h|h
  · exact gridPaidChecksOr_sound2039 C.known x h
  · intro guard
    have ep : endpointNumeric2039 x=true := endpointNumeric_of_window2039 guard.2.1
    have kp : oldArithmeticNumeric2039 x=true :=
      oldArithmeticNumeric_of_postFA2039 guard.1 guard.2.1
    have dp : dpHitNumeric2039 C.dp x=false := dpHitNumeric_nonhit2039 C.dp guard.1
    have h' : (formerOldCheckA2039 C.moreOld x || gridPaidChecksOr2039 C.paid x)=true := by
      simpa [rankBandRowCheck2039,ep,kp,dp] using h
    rcases (Bool.or_eq_true _ _).mp h' with ho|hp
    · exact (formerOldCheckA_sound2039 C.moreOld x ho guard).elim
    · exact gridPaidChecksOr_sound2039 C.paid x hp guard

def faLazyWidthCheck2039 (C : FALazyChecks2039) (a b : Nat) : Bool :=
  (closedRange2039 (rowRankLow2039 a b) (rowRankHigh2039 931 a b)).all
    fun r=>faLazyRowCheck2039 C ⟨a,b,r⟩

/-- Exact uncovered CHECKER labels, not true membership of Box193.
A false checker result does not assert nongeneric rank or genuine residual. -/
def faLazyUncoveredRanks2039 (C : FALazyChecks2039) (a b : Nat) : List Nat :=
  (closedRange2039 (rowRankLow2039 a b) (rowRankHigh2039 931 a b)).filter
    fun r=> !(faLazyRowCheck2039 C ⟨a,b,r⟩)

noncomputable def faLazyWidthRecord2039 (C : FALazyChecks2039) (a b : Nat)
    (ok : faLazyWidthCheck2039 C a b=true) : WidthBoxProof2039 PostDPFA2039 :=
  ⟨a,b,by
    intro x y r h w q mixed one either any
    obtain ⟨raw,ea,eb⟩:=h
    subst x
    subst y
    have bounds:=literalWindow_rankBandBounds2039 (rCap:=931) ((fa_width2039 raw.1).2.2.2) w
    unfold faLazyWidthCheck2039 at ok
    have hit:=List.all_eq_true.mp ok r (mem_closedRange2039.mpr bounds)
    exact faLazyRowSound2039 C ⟨a,b,r⟩ hit ⟨raw,w,q,mixed,one,either,any⟩⟩

def faLazyFullCheck2039 (casesAt : Nat → Nat → FALazyChecks2039) : Bool :=
  (closedRange2039 13 24).all fun a =>
    (closedRange2039 a 64).all fun b => faLazyWidthCheck2039 (casesAt a b) a b

/-- No whole check runs simply from having this theorem. Independent accepted
width records can instead be fed to original postFA_box_from_widthBoxProofMetadata2039. -/
theorem faLazyFullSound2039 (casesAt : Nat → Nat → FALazyChecks2039)
    (ok : faLazyFullCheck2039 casesAt=true) : Box193 PostDPFA2039 := by
  intro a b r raw w q mixed one either any
  obtain ⟨ha,na,hb,_⟩:=fa_width2039 raw.1
  unfold faLazyFullCheck2039 at ok
  have row:=List.all_eq_true.mp ok a (mem_closedRange2039.mpr ⟨ha,na⟩)
  have col:=List.all_eq_true.mp row b (mem_closedRange2039.mpr ⟨w.2.1,hb⟩)
  exact (faLazyWidthRecord2039 (casesAt a b) a b col).proof a b r
    ⟨raw,rfl,rfl⟩ w q mixed one either any

/-- Unconditional exact next-scope equivalence for ANY sound checkers.
This is checked-by-selected-record complement, not a redefinition of the
original scope or an assertion of all true remaining points. -/
def faLazyRemainder2039 (casesAt : Nat → Nat → FALazyChecks2039) : Scope :=
  fun a b r=>PostDPFA2039 a b r ∧ faLazyRowCheck2039 (casesAt a b) ⟨a,b,r⟩=false

theorem faLazyTrim2039 (casesAt : Nat → Nat → FALazyChecks2039) :
    Box193 PostDPFA2039 ↔ Box193 (faLazyRemainder2039 casesAt) := by
  constructor
  · intro H a b r h
    exact H a b r h.1
  · intro H a b r raw w q mixed one either any
    cases e : faLazyRowCheck2039 (casesAt a b) ⟨a,b,r⟩
    · exact H a b r ⟨raw,e⟩ w q mixed one either any
    · exact faLazyRowSound2039 (casesAt a b) ⟨a,b,r⟩ e
        ⟨raw,w,q,mixed,one,either,any⟩

#print axioms faPriorBandPaid2039
#print axioms faPriorWidthPaid2039
#print axioms faLazyRowSound2039
#print axioms faLazyWidthRecord2039
#print axioms faLazyFullSound2039
#print axioms faLazyTrim2039
end RectangularH3.DotFiniteNarrow2039
~~~

## Exact type audit (new separate file)
~~~lean
import FALazyProducer2039
import FALazyWidthDispatch2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
#check @faLazyScalarPaid2039
#check @faLazyGroupPaid2039
#check @faLazyDirectPaid2039
#check @faLazyColorPaid2039
#check @faLazyDP2039
#check @faPriorBandPaid2039
#check @faPriorWidthPaid2039
#check @faLazyRowSound2039
#check @faLazyWidthRecord2039
#check @faLazyFullSound2039
#check @faLazyTrim2039
#print axioms faLazyScalarPaid2039
#print axioms faLazyGroupPaid2039
#print axioms faLazyDirectPaid2039
#print axioms faLazyColorPaid2039
#print axioms faLazyDP2039
#print axioms faPriorBandPaid2039
#print axioms faPriorWidthPaid2039
#print axioms faLazyRowSound2039
#print axioms faLazyWidthRecord2039
#print axioms faLazyFullSound2039
#print axioms faLazyTrim2039
~~~

Root actual proof bridge already exists: postFA_box_from_widthBoxProofMetadata2039 in accepted former-width-metadata-2039-v2 with manifest SHA f9b8325e8101601e7772c221a46972f0e0984c8090f317ae86c44b2481e515cc. Prefer separate actual faLazyWidthRecord2039 results in each bounded slot and append metadata record. Do not execute full .all monolithically. Full test only if measured resources permit and parent explicitly approves. The unconditional trim theorem is useful even without all checks succeeding; it retains original seven Box193 guards and simply subtracts independently sound check successes.

Source-only risk: Lean elaboration/instance names or rfl reduction may need local fixes. No unverified numerical claim.
