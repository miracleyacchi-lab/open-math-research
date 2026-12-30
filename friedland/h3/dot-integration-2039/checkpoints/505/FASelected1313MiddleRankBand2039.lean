import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FASelected1313DirectFastRow105Paid2039
import FASelected1313DirectFast106108Batch01Paid2039
import FASelected1313DirectFast106108Batch02Paid2039

/-! SOURCE ONLY full exact guarded W13×13 rank band [104,109]. Empty
DP lookup conservative; actual paid records only, exact old Hard/Flow prefix.
No old literal check/rank proof repeat, no other band or width closure. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1313MiddleRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def noDP2039 : ExecutableDPWitness2039 := fun _=>none
noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := [FA1313DirectFast1052039.paid1052039,FA1313DirectFast106108Batch012039.paidRecord2039,FA1313DirectFast106108Batch022039.paidRecord2039]

theorem bandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
      (gridPaidChecksOr2039 paid2039) noDP2039 13 13 104 109=true := by
  decide +kernel

noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 13 :=
  rankBandProofA2039 (formerOldCheckA2039 [])
    (gridPaidChecksOr2039 paid2039) noDP2039 13 13 104 109
    (formerOldCheckA_sound2039 [])
    (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039

theorem rankBandCover2039 :
    ∀ r, 104≤r → r≤109 → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ :=
  rankBandProof2039.cover

#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1313MiddleRankBand2039
