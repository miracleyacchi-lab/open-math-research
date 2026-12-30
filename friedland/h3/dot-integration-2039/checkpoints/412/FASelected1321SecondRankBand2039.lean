import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FASelected1321SecondBandPaid2039
import FASelected1321DirectRow167Paid2039
import FASelected1321DirectRow173Paid2039
import FASelected1321DirectRow174Paid2039
import FASelected1321DirectRow175Paid2039
import FASelected1321DirectRow176Paid2039
import FAWidth13x21DPData2039

/-! SOURCE ONLY until every one of the five exact W13×21 direct original
checker/paid modules has actual strict/K/type evidence. Uses already actual
second scalar paid 4, independent exact direct paid 5, existing Hard/Flow
prefix and original DP witness lookup; evaluates only [159,176]. No membership
count or complete-width claim. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1321SecondRankBand2039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteCoverage2039.DotWidth13x212039
open RectangularH3.DotFiniteNarrow2039.FA1321SelectedEight2039
open RectangularH3.DotFiniteNarrow2039.FA1321SelectedDirectFive2039

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) :=
  [secondPaidRecord2039,paid1672039,paid1732039,paid1742039,paid1752039,paid1762039]

theorem secondBandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
      (gridPaidChecksOr2039 paid2039) dpLookup2039 13 21 159 176=true := by
  decide +kernel

noncomputable def secondRankBandProof2039 : RankBandProof2039 PostDPFA2039 13 21 :=
  rankBandProofA2039 (formerOldCheckA2039 [])
    (gridPaidChecksOr2039 paid2039) dpLookup2039 13 21 159 176
    (formerOldCheckA_sound2039 [])
    (gridPaidChecksOr_sound2039 paid2039) secondBandCheck_true2039

theorem secondRankBandCover2039 :
    ∀ r, 159≤r → r≤176 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ :=
  secondRankBandProof2039.cover

#print axioms secondBandCheck_true2039
#print axioms secondRankBandProof2039
#print axioms secondRankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1321SecondRankBand2039
