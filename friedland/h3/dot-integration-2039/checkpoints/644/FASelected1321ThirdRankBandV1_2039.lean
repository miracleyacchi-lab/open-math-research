import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FBFormerRidgeScanBridge2039
import QRW13SmallBankPostDPFARecord2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1321ThirdRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def bankCheck2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=21 ∧ x.r∈([179,180,181,182,183,184]:List Nat)) &&
  FormerBankNumeric.acceptsVRow2039 x
theorem bankSound2039 : ∀ x, bankCheck2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  exact formerAcceptsV_oldSoundA2039 x ((Bool.and_eq_true _ _).mp h).2
def ridgeCheck2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=21 ∧ x.r=185) && FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705 x
theorem ridgeSound2039 : ∀ x, ridgeCheck2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  exact formerRidgeAt1126_oldSoundA2039 x ((Bool.and_eq_true _ _).mp h).2
def more2039 : List (OldSoundChecker2039 PostDPFA2039) :=
  [⟨bankCheck2039,bankSound2039⟩,⟨ridgeCheck2039,ridgeSound2039⟩]
def noDP2039 : ExecutableDPWitness2039 := fun _=>none
noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) :=
  [W13SmallBankPaid2039.common25PaidRecord]
theorem thirdBandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more2039)
      (gridPaidChecksOr2039 paid2039) noDP2039 13 21 177 191=true := by
  decide +kernel
noncomputable def thirdRankBandProof2039 : RankBandProof2039 PostDPFA2039 13 21 :=
  rankBandProofA2039 (formerOldCheckA2039 more2039)
    (gridPaidChecksOr2039 paid2039) noDP2039 13 21 177 191
    (formerOldCheckA_sound2039 more2039)
    (gridPaidChecksOr_sound2039 paid2039) thirdBandCheck_true2039
theorem thirdRankBandCover2039 :
    ∀ r, 177≤r → r≤191 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ :=
  thirdRankBandProof2039.cover
#print axioms bankSound2039
#print axioms ridgeSound2039
#print axioms thirdBandCheck_true2039
#print axioms thirdRankBandProof2039
#print axioms thirdRankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1321ThirdRankBand2039
