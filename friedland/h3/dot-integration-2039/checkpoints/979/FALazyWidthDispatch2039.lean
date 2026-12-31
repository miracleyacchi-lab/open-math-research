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
