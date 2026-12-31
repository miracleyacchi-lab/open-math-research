import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FinitePostDPGridPaidChecksOr2039
import FA1313JDirect96ActualPaid2039

/-! SOURCE ONLY full exact guarded W13×13 rank band [95,97]. Empty
DP lookup conservative; actual paid records only, exact old Hard/Flow prefix.
No old literal check/rank proof repeat, no other band or width closure. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1313Low9597RankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def noDP2039 : ExecutableDPWitness2039 := fun _=>none
noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := [FA1313JDirect96ActualPaid2039.paid962039]

theorem bandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
      (gridPaidChecksOr2039 paid2039) noDP2039 13 13 95 97=true := by
  decide +kernel

noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 13 :=
  rankBandProofA2039 (formerOldCheckA2039 [])
    (gridPaidChecksOr2039 paid2039) noDP2039 13 13 95 97
    (formerOldCheckA_sound2039 [])
    (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039

theorem rankBandCover2039 :
    ∀ r, 95≤r → r≤97 → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ :=
  rankBandProof2039.cover

#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1313Low9597RankBand2039
