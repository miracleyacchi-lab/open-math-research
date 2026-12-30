import FBFAFormerOldWidthConsumer2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteCoverage2039.DotWidth13x212039

example (more : List (OldSoundChecker2039 PostDPFA2039))
    (paidCheck : RankRow2039 → Bool)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFA2039 x)
    (verified : formerFA13x21Check2039 more paidCheck=true) :
    Box193 (AtWidth2039 PostDPFA2039 13 21) :=
  formerFA13x21Box2039 more paidCheck paidSound verified

example (more : List (OldSoundChecker2039 PostDPFA2039))
    (paidCheck : RankRow2039 → Bool)
    (verified : formerFA13x21Check2039 more paidCheck=true) :
    WidthShard2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more)
      paidCheck dpLookup2039 931 :=
  formerFA13x21Shard2039 more paidCheck verified

example (wit : ExecutableDPWitness2039) (a b : Nat)
    (more : List (OldSoundChecker2039 PostDPFB2039))
    (paidCheck : RankRow2039 → Bool)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 PostDPFB2039 x)
    (verified : formerFBOneWidthCheck2039 wit a b more paidCheck=true) :
    Box193 (AtWidth2039 PostDPFB2039 a b) :=
  formerFBOneWidthBox2039 wit a b more paidCheck paidSound verified

example (wit : ExecutableDPWitness2039) (a b : Nat)
    (more : List (OldSoundChecker2039 PostDPFB2039))
    (paidCheck : RankRow2039 → Bool)
    (verified : formerFBOneWidthCheck2039 wit a b more paidCheck=true) :
    WidthShard2039 oldArithmeticNumeric2039 (formerOldCheckB2039 more)
      paidCheck wit 5556 :=
  formerFBOneWidthShard2039 wit a b more paidCheck verified

#check @RectangularH3.DotFiniteNarrow2039.formerFA13x21Box2039
#check @RectangularH3.DotFiniteNarrow2039.formerFA13x21Shard2039
#check @RectangularH3.DotFiniteNarrow2039.formerFBOneWidthBox2039
#check @RectangularH3.DotFiniteNarrow2039.formerFBOneWidthShard2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerFA13x21Box2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerFA13x21Shard2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerFBOneWidthBox2039
#print axioms RectangularH3.DotFiniteNarrow2039.formerFBOneWidthShard2039
