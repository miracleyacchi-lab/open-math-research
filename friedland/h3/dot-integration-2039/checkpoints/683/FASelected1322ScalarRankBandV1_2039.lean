import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FinitePostDPGridPaidChecksOr2039
import FASelected1322Scalar164165PaidV1_2039
import FASelected1322Scalar167170PaidV1_2039
import FASelected1322Scalar171173PaidV1_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1322ScalarRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def dpLookup2039 : ExecutableDPWitness2039 := fun _=>none
noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := [FA1322Scalar1641652039.paidRecord2039,FA1322Scalar1671702039.paidRecord2039,FA1322Scalar1711732039.paidRecord2039]
theorem bandCheck_true2039 : rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 paid2039) dpLookup2039 13 22 164 173=true := by decide +kernel
noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 22 := rankBandProofA2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 paid2039) dpLookup2039 13 22 164 173 (formerOldCheckA_sound2039 []) (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039
theorem rankBandCover2039 : ∀ r : Nat, 164 ≤ r → r ≤ 173 → ExactGridRowCover2039 PostDPFA2039 ⟨13,22,r⟩ := rankBandProof2039.cover
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1322ScalarRankBand2039
