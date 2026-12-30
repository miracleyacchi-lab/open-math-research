import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FinitePostDPGridPaidChecksOr2039
import FAWidth13x21DPData2039
import FBFAWidthProofMetadata2039

/-! SOURCE ONLY fixed-width typed applications of Four's rank-band proof
    combinator, not another combinator. Its generic module still requires
    actual acceptance before this application can be used. Every band needs
    a genuine checked Boolean certificate and actual old/paid records.
    No rank check/metadata is evaluated here. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteCoverage2039.DotWidth13x212039

/-- Fixed original 13×21 DP lookup (three supplied proposals are checked by
    original DP29, never assumed), genuine old/paid lists per rank band. -/
def fa13x21BandRecordsCheck2039 (lo hi : Nat)
    (more : List (OldSoundChecker2039 PostDPFA2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFA2039)) : Bool :=
  rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more)
    (gridPaidChecksOr2039 paid) dpLookup2039 13 21 lo hi

/-- Use this same expression at [137,158], [159,176], [177,192],
    [193,209] or any independently proved subdivision. `verified` must be
    supplied as an actual theorem, not assumed from a planning list. -/
def fa13x21BandProofOfRecords2039 (lo hi : Nat)
    (more : List (OldSoundChecker2039 PostDPFA2039))
    (paid : List (GridPaidSoundChecker2039 PostDPFA2039))
    (verified : fa13x21BandRecordsCheck2039 lo hi more paid=true) :
    RankBandProof2039 PostDPFA2039 13 21 :=
  rankBandProofA2039 (formerOldCheckA2039 more) (gridPaidChecksOr2039 paid)
    dpLookup2039 13 21 lo hi (formerOldCheckA_sound2039 more)
    (gridPaidChecksOr_sound2039 paid) verified

/-- A complete heterogeneous genuine band list supplies just this width.
    Metadata checks the FULL original necessary interval, not a roster. -/
def fa13x21WidthProofOfBandRecords2039
    (bands : List (RankBandProof2039 PostDPFA2039 13 21))
    (covered : rankBandMetadataCheck2039 bands (rowRankLow2039 13 21)
      (rowRankHigh2039 931 13 21)=true) :
    WidthBoxProof2039 PostDPFA2039 :=
  ⟨13,21,box193A_of_rankBandMetadata2039 13 21 bands covered⟩

-- This is only a reusable typed record application. No proof of any of:
-- fa13x21BandRecordsCheck2039 137 158 ... = true
-- fa13x21BandRecordsCheck2039 159 176 ... = true
-- actual metadata coverage, or any other .all evaluation, is provided.
end RectangularH3.DotFiniteNarrow2039
