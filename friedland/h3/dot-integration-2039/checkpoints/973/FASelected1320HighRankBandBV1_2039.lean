import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FBFormerRidgeScanBridge2039
import FC985SuppliedExactFA2039
import FinitePostDPGridPaidChecksOr2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1320HighRankBandB2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def bankCheck2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=20 ∧ ((186 ≤ x.r ∧ x.r ≤ 189) ∨ x.r=196)) && FormerBankNumeric.acceptsVRow2039 x
theorem bankSound2039 : ∀ x, bankCheck2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  exact formerAcceptsV_oldSoundA2039 x ((Bool.and_eq_true _ _).mp h).2
def ridgeCheck2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=20 ∧ (x.r=185)) && FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705 x
theorem ridgeSound2039 : ∀ x, ridgeCheck2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  exact formerRidgeAt1126_oldSoundA2039 x ((Bool.and_eq_true _ _).mp h).2
def fcCheck2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=20 ∧ (190 ≤ x.r ∧ x.r ≤ 194)) && FC985Numeric.suppliedHit2039 x ⟨4,66,260-x.r⟩
theorem fcSound2039 : ∀ x, fcCheck2039 x=true → ¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x h
  exact fc985Supplied_oldSoundA2039 x ⟨4,66,260-x.r⟩ ((Bool.and_eq_true _ _).mp h).2
def more2039 : List (OldSoundChecker2039 PostDPFA2039) := [⟨bankCheck2039,bankSound2039⟩,⟨ridgeCheck2039,ridgeSound2039⟩,⟨fcCheck2039,fcSound2039⟩]
def noDP2039 : ExecutableDPWitness2039 := fun _=>none
def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := []
theorem bandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more2039)
      (gridPaidChecksOr2039 paid2039) noDP2039 13 20 185 196=true := by
  decide +kernel
noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 20 :=
  rankBandProofA2039 (formerOldCheckA2039 more2039)
    (gridPaidChecksOr2039 paid2039) noDP2039 13 20 185 196
    (formerOldCheckA_sound2039 more2039)
    (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039
theorem rankBandCover2039 :
    ∀ r : Nat, 185 ≤ r → r ≤ 196 → ExactGridRowCover2039 PostDPFA2039 ⟨13,20,r⟩ := rankBandProof2039.cover
#print axioms bankSound2039
#print axioms ridgeSound2039
#print axioms fcSound2039
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1320HighRankBandB2039
