import FBFAFormerOldWidthConsumer2039
import FBFAWidthProofMetadata2039
import FinitePostDPGridPaidChecksOr2039

/-! SOURCE-ONLY direct composition of actual old/paid proof records into
    actual local WidthBoxProof records. The local arithmetic equality
    is explicit, never evaluated here. Different widths may use
    different proof record lists and DP lookups. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Generic original FA width check, actual old prefix and paid OR.
    This is the existing exact accepted width proof obligation with
    literal cap931, not a replacement rank window. -/
def faWidthRecordsCheck2039 (wit : ExecutableDPWitness2039)
    (a b : Nat) (more : List (OldSoundChecker2039 PostDPFA2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFA2039)) : Bool :=
  (executableResidualSlice2039 oldArithmeticNumeric2039 wit 931 a b).all
    (fun x=>formerOldCheckA2039 more x || gridPaidChecksOr2039 paid x)

/-- One genuine FA width proof record, given actual checked arithmetic
    and proof-bearing old/paid lists. No common checker parameter. -/
def faWidthBoxProofOfRecords2039 (wit : ExecutableDPWitness2039)
    (a b : Nat) (more : List (OldSoundChecker2039 PostDPFA2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFA2039))
    (verified : faWidthRecordsCheck2039 wit a b more paid=true) :
    WidthBoxProof2039 PostDPFA2039 :=
  ⟨a,b,box193_of_oneWidthGridChunk2039 oldArithmeticNumeric2039
    (formerOldCheckA2039 more) (gridPaidChecksOr2039 paid) wit 931 a b
    (fun _ raw w => mem_executableSliceA2039 oldArithmeticNumeric2039 wit raw w
      (oldArithmeticNumeric_of_postFA2039 raw w))
    (formerOldCheckA_sound2039 more) (gridPaidChecksOr_sound2039 paid) verified⟩

/-- Existing 13×21 lookup unchanged, with genuine paid proof OR. -/
def fa13x21BoxProofOfRecords2039
    (more : List (OldSoundChecker2039 PostDPFA2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFA2039))
    (verified : formerFA13x21Check2039 more (gridPaidChecksOr2039 paid)=true) :
    WidthBoxProof2039 PostDPFA2039 :=
  ⟨13,21,formerFA13x21Box2039 more (gridPaidChecksOr2039 paid)
    (gridPaidChecksOr_sound2039 paid) verified⟩

/-- Original FB width guard cap5556, using actual old and paid proof
    records with the exact existing conditional consumer. -/
def fbWidthBoxProofOfRecords2039 (wit : ExecutableDPWitness2039)
    (a b : Nat) (more : List (OldSoundChecker2039 PostDPFB2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFB2039))
    (verified : formerFBOneWidthCheck2039 wit a b more (gridPaidChecksOr2039 paid)=true) :
    WidthBoxProof2039 PostDPFB2039 :=
  ⟨a,b,formerFBOneWidthBox2039 wit a b more (gridPaidChecksOr2039 paid)
    (gridPaidChecksOr_sound2039 paid) verified⟩

#print axioms faWidthBoxProofOfRecords2039
#print axioms fa13x21BoxProofOfRecords2039
#print axioms fbWidthBoxProofOfRecords2039
end RectangularH3.DotFiniteNarrow2039
