import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FinitePostDPGridPaidChecksOr2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1313Old9597Compatible2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def noDP2039 : ExecutableDPWitness2039 := fun _=>none
noncomputable def emptyPaid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := []
theorem check952039 : rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
    (gridPaidChecksOr2039 emptyPaid2039) noDP2039 13 13 95 95=true := by decide +kernel
theorem check972039 : rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
    (gridPaidChecksOr2039 emptyPaid2039) noDP2039 13 13 97 97=true := by decide +kernel
noncomputable def band952039 : RankBandProof2039 PostDPFA2039 13 13 :=
  rankBandProofA2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 emptyPaid2039)
    noDP2039 13 13 95 95 (formerOldCheckA_sound2039 []) (gridPaidChecksOr_sound2039 emptyPaid2039) check952039
noncomputable def band972039 : RankBandProof2039 PostDPFA2039 13 13 :=
  rankBandProofA2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 emptyPaid2039)
    noDP2039 13 13 97 97 (formerOldCheckA_sound2039 []) (gridPaidChecksOr_sound2039 emptyPaid2039) check972039
theorem cover952039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,95⟩ :=
  band952039.cover 95 (by decide) (by decide)
theorem cover972039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,97⟩ :=
  band972039.cover 97 (by decide) (by decide)
#print axioms check952039
#print axioms check972039
#print axioms band952039
#print axioms band972039
#print axioms cover952039
#print axioms cover972039
end RectangularH3.DotFiniteNarrow2039.FA1313Old9597Compatible2039
