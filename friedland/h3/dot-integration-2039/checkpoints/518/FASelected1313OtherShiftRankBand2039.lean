import FinitePostDPRankBandProof2039
import FinitePostDPGridPaidChecksOr2039
import FBFAFormerOldPrefix2039
import FAFirstSelectedScalarGroupPaidRecords2039
import FASelected1313OtherShift100102103Batch01Paid2039
import FASelected1313OtherShift100102103Batch02Paid2039

/-! SOURCE ONLY full exact W13×13 rank band [99,103], five ranks.
Rank 99 has no original endpoint; actual original scalar row producers for
100,101,102,103 carry genuine accepted conditional paid proof records.
No old Row.check, no prior fast proof re-evaluation, empty DP lookup
conservative, all seven original guards retained. No other band or width. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1313OtherShiftRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def noDP2039 : ExecutableDPWitness2039 := fun _=>none
noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) :=
  [FA1313OtherShift100102103Batch012039.paidRecord2039,
   faFirstScalarPaidRecord2039,
   FA1313OtherShift100102103Batch022039.paidRecord2039]

theorem bandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
      (gridPaidChecksOr2039 paid2039) noDP2039 13 13 99 103=true := by
  decide +kernel

noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 13 :=
  rankBandProofA2039 (formerOldCheckA2039 [])
    (gridPaidChecksOr2039 paid2039) noDP2039 13 13 99 103
    (formerOldCheckA_sound2039 [])
    (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039

theorem rankBandCover2039 :
    ∀ r, 99≤r → r≤103 → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ :=
  rankBandProof2039.cover

#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1313OtherShiftRankBand2039
