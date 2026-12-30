import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FBFA13x21TwoLiteLiteral2039
import FASelected1321EarlyBandPaid2039
import FAWidth13x21DPData2039

/-! SOURCE ONLY until the actual rank-band generic and TwoLite literal
    theorem both pass. This checks only every rank in [137,158], including
    non-candidate ranks, with actual Hard/Flow + TwoLite old soundness and
    the four already validated original scalar physical rows. It does NOT
    derive or assert the complete 13×21 width or any true residual count. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1321FirstRankBand2039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteCoverage2039.DotWidth13x212039
open RectangularH3.DotFiniteNarrow2039.FA1321SelectedEight2039

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def more2039 : List (OldSoundChecker2039 PostDPFA2039) :=
  [⟨twoLite13x21OldHit2039,twoLite13x21OldSound2039⟩]

noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) :=
  [earlyPaidRecord2039]

theorem firstBandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more2039)
      (gridPaidChecksOr2039 paid2039) dpLookup2039 13 21 137 158=true := by
  decide +kernel

noncomputable def firstRankBandProof2039 : RankBandProof2039 PostDPFA2039 13 21 :=
  rankBandProofA2039 (formerOldCheckA2039 more2039)
    (gridPaidChecksOr2039 paid2039) dpLookup2039 13 21 137 158
    (formerOldCheckA_sound2039 more2039)
    (gridPaidChecksOr_sound2039 paid2039) firstBandCheck_true2039

-- Exact literal band endpoints, independent of the later heterogeneous
-- width metadata. The validated actual proof retains all seven guards.
theorem firstRankBandCover2039 :
    ∀ r, 137≤r → r≤158 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ :=
  firstRankBandProof2039.cover

#print axioms firstBandCheck_true2039
#print axioms firstRankBandProof2039
#print axioms firstRankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1321FirstRankBand2039
