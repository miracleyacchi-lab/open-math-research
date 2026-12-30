import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FBFormerBankBridge2039
import FC9851321Literal2039
import FinitePostDPGridPaidChecksOr2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1321FourthRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def bankCheck2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=21 ∧ x.r∈([194,197,198,199,200]:List Nat)) && FormerBankNumeric.acceptsVRow2039 x
theorem bankSound2039 : ∀ x,bankCheck2039 x=true→¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  exact formerAcceptsV_oldSoundA2039 x ((Bool.and_eq_true _ _).mp h).2
def more2039 : List (OldSoundChecker2039 PostDPFA2039) :=
  [⟨bankCheck2039,bankSound2039⟩,⟨fc9851321OldHit2039,fc9851321OldSound2039⟩]
def noDP2039 : ExecutableDPWitness2039 := fun _=>none
def noPaid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := []
theorem fourthBandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more2039)
      (gridPaidChecksOr2039 noPaid2039) noDP2039 13 21 193 206=true := by
  decide +kernel
noncomputable def fourthRankBandProof2039 : RankBandProof2039 PostDPFA2039 13 21 :=
  rankBandProofA2039 (formerOldCheckA2039 more2039)
    (gridPaidChecksOr2039 noPaid2039) noDP2039 13 21 193 206
    (formerOldCheckA_sound2039 more2039)
    (gridPaidChecksOr_sound2039 noPaid2039) fourthBandCheck_true2039
theorem fourthRankBandCover2039 :
    ∀ r : Nat, 193 ≤ r → r ≤ 206 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ := fourthRankBandProof2039.cover
theorem lastBandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 [])
      (gridPaidChecksOr2039 noPaid2039) noDP2039 13 21 208 209=true := by
  decide +kernel
noncomputable def lastRankBandProof2039 : RankBandProof2039 PostDPFA2039 13 21 :=
  rankBandProofA2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 noPaid2039)
    noDP2039 13 21 208 209 (formerOldCheckA_sound2039 [])
    (gridPaidChecksOr_sound2039 noPaid2039) lastBandCheck_true2039
theorem lastRankBandCover2039 :
    ∀ r : Nat, 208 ≤ r → r ≤ 209 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ := lastRankBandProof2039.cover
#print axioms bankSound2039
#print axioms fourthBandCheck_true2039
#print axioms fourthRankBandProof2039
#print axioms fourthRankBandCover2039
#print axioms lastBandCheck_true2039
#print axioms lastRankBandProof2039
#print axioms lastRankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1321FourthRankBand2039
