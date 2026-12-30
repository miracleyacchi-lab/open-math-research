import FBFAExactWidthProofRecords2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example (wit : ExecutableDPWitness2039) (a b : Nat)
    (more : List (OldSoundChecker2039 PostDPFA2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFA2039))
    (verified : faWidthRecordsCheck2039 wit a b more paid=true) :
    WidthBoxProof2039 PostDPFA2039 :=
  faWidthBoxProofOfRecords2039 wit a b more paid verified

example (more : List (OldSoundChecker2039 PostDPFA2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFA2039))
    (verified : formerFA13x21Check2039 more (gridPaidChecksOr2039 paid)=true) :
    WidthBoxProof2039 PostDPFA2039 :=
  fa13x21BoxProofOfRecords2039 more paid verified

example (wit : ExecutableDPWitness2039) (a b : Nat)
    (more : List (OldSoundChecker2039 PostDPFB2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFB2039))
    (verified : formerFBOneWidthCheck2039 wit a b more (gridPaidChecksOr2039 paid)=true) :
    WidthBoxProof2039 PostDPFB2039 :=
  fbWidthBoxProofOfRecords2039 wit a b more paid verified

#check @RectangularH3.DotFiniteNarrow2039.faWidthBoxProofOfRecords2039
#check @RectangularH3.DotFiniteNarrow2039.fa13x21BoxProofOfRecords2039
#check @RectangularH3.DotFiniteNarrow2039.fbWidthBoxProofOfRecords2039
#print axioms RectangularH3.DotFiniteNarrow2039.faWidthBoxProofOfRecords2039
#print axioms RectangularH3.DotFiniteNarrow2039.fa13x21BoxProofOfRecords2039
#print axioms RectangularH3.DotFiniteNarrow2039.fbWidthBoxProofOfRecords2039
