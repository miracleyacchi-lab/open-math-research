import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FinitePostDPGridPaidChecksOr2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1322InitialRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def dpLookup2039 : ExecutableDPWitness2039 := fun _=>none
def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := []
theorem bandCheck_true2039 : rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 paid2039) dpLookup2039 13 22 144 154=true := by decide +kernel
noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 22 := rankBandProofA2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 paid2039) dpLookup2039 13 22 144 154 (formerOldCheckA_sound2039 []) (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039
theorem rankBandCover2039 : ∀ r : Nat, 144 ≤ r → r ≤ 154 → ExactGridRowCover2039 PostDPFA2039 ⟨13,22,r⟩ := rankBandProof2039.cover
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1322InitialRankBand2039
