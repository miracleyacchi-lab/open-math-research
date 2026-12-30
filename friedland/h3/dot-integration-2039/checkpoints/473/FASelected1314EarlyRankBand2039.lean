import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FAFirstSelectedScalarGroupPaidRecords2039
import FASelectedFast1314GroupRow103Paid2039
import FASelected1314ColorRow100Paid2039

/-! SOURCE ONLY. Exact full necessary early rank interval [92,104], W13×14.
All 13 ranks, not candidate-only. Existing accepted original Hard/Flow old
proof prefix and three actual physical guarded paid rows. No DP witness lookup
supplied (conservative). No earlier literal validity evaluation, no other
band or true residual membership claim. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1314EarlyRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def noDP2039 : ExecutableDPWitness2039 := fun _=>none

noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) :=
  [FA1314Color1002039.paid1002039,faFirstGroupPaidRecord2039,FA1314FastGroup1032039.paid1032039]

theorem earlyBandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
      (gridPaidChecksOr2039 paid2039) noDP2039 13 14 92 104=true := by
  decide +kernel

noncomputable def earlyRankBandProof2039 : RankBandProof2039 PostDPFA2039 13 14 :=
  rankBandProofA2039 (formerOldCheckA2039 [])
    (gridPaidChecksOr2039 paid2039) noDP2039 13 14 92 104
    (formerOldCheckA_sound2039 [])
    (gridPaidChecksOr_sound2039 paid2039) earlyBandCheck_true2039

theorem earlyRankBandCover2039 :
    ∀ r, 92≤r → r≤104 → ExactGridRowCover2039 PostDPFA2039 ⟨13,14,r⟩ :=
  earlyRankBandProof2039.cover

#print axioms earlyBandCheck_true2039
#print axioms earlyRankBandProof2039
#print axioms earlyRankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1314EarlyRankBand2039
