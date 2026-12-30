import FBFAFormerOldPrefix2039
import FAWidth13x21Certificate2039

/-! SOURCE-ONLY exact local width consumer, not a numerical certificate.
    Reuses Four's original 13×21 chunk unchanged and exact accepted
    Hard/Flow proof records. No paid row or .all proof is supplied here. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteNarrow2039.DotWidth13x212039
open RectangularH3.DotFiniteCoverage2039.DotWidth13x212039

/-- Keep the existing proposed DP lookup and existing exact old keep filter.
    The additional checker list consists of actual original proof records. -/
def formerFA13x21Check2039
    (more : List (OldSoundChecker2039 PostDPFA2039))
    (paidCheck : RankRow2039 → Bool) : Bool :=
  chunkCheck2039 (formerOldCheckA2039 more) paidCheck

/-- Sole local arithmetic obligation remains an explicit actual equality.
    paidSound is an original exact GridSpan-under-guard theorem. -/
theorem formerFA13x21Box2039
    (more : List (OldSoundChecker2039 PostDPFA2039))
    (paidCheck : RankRow2039 → Bool)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFA2039 x)
    (verified : formerFA13x21Check2039 more paidCheck=true) :
    Box193 (AtWidth2039 PostDPFA2039 13 21) :=
  chunkBox1932039 (formerOldCheckA2039 more) paidCheck
    (formerOldCheckA_sound2039 more) paidSound verified

/-- The same checked local proof can be retained as one width shard for
    exact global metadata assembly; does not assert other widths. -/
def formerFA13x21Shard2039
    (more : List (OldSoundChecker2039 PostDPFA2039))
    (paidCheck : RankRow2039 → Bool)
    (verified : formerFA13x21Check2039 more paidCheck=true) :
    WidthShard2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more)
      paidCheck dpLookup2039 931 :=
  chunkShard2039 (formerOldCheckA2039 more) paidCheck verified

/-- FB analogue for one arbitrary specified width, using the original
    FB keep necessity and literal rank cap. Caller supplies the DP lookup
    and exact proof records, not a candidate residual list. -/
def formerFBOneWidthCheck2039 (wit : ExecutableDPWitness2039)
    (a b : Nat) (more : List (OldSoundChecker2039 PostDPFB2039))
    (paidCheck : RankRow2039 → Bool) : Bool :=
  (executableResidualSlice2039 oldArithmeticNumeric2039 wit 5556 a b).all
    (fun x=>formerOldCheckB2039 more x || paidCheck x)

theorem formerFBOneWidthBox2039 (wit : ExecutableDPWitness2039)
    (a b : Nat) (more : List (OldSoundChecker2039 PostDPFB2039))
    (paidCheck : RankRow2039 → Bool)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFB2039 x)
    (verified : formerFBOneWidthCheck2039 wit a b more paidCheck=true) :
    Box193 (AtWidth2039 PostDPFB2039 a b) :=
  box193_of_oneWidthGridChunk2039 oldArithmeticNumeric2039
    (formerOldCheckB2039 more) paidCheck wit 5556 a b
    (fun _ raw w=>mem_executableSliceB2039 oldArithmeticNumeric2039 wit raw w
      (oldArithmeticNumeric_of_postFB2039 raw w))
    (formerOldCheckB_sound2039 more) paidSound verified

def formerFBOneWidthShard2039 (wit : ExecutableDPWitness2039)
    (a b : Nat) (more : List (OldSoundChecker2039 PostDPFB2039))
    (paidCheck : RankRow2039 → Bool)
    (verified : formerFBOneWidthCheck2039 wit a b more paidCheck=true) :
    WidthShard2039 oldArithmeticNumeric2039 (formerOldCheckB2039 more)
      paidCheck wit 5556 :=
  oneWidthShard2039 oldArithmeticNumeric2039 (formerOldCheckB2039 more)
    paidCheck wit 5556 a b verified

#print axioms formerFA13x21Box2039
#print axioms formerFA13x21Shard2039
#print axioms formerFBOneWidthBox2039
#print axioms formerFBOneWidthShard2039
end RectangularH3.DotFiniteNarrow2039
