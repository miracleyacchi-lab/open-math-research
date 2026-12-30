import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FiniteOldGuard2039
import FinitePostDPGridPaidChecksOr2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1322TwoLiteBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
private noncomputable def twoLiteDec2039 (a b t : Nat) : Decidable (TwoLite40.accept a b t) := by
  unfold TwoLite40.accept u5OriginalRealTwoPacketSeatsDec26
  dsimp only
  infer_instance
theorem twoLite159_actual2039 : TwoLite40.accept 13 22 8 :=
  @of_decide_eq_true _ (twoLiteDec2039 13 22 8) (by decide +kernel)
theorem twoLite161_actual2039 : TwoLite40.accept 13 22 9 :=
  @of_decide_eq_true _ (twoLiteDec2039 13 22 9) (by decide +kernel)
theorem twoLite162_actual2039 : TwoLite40.accept 13 22 10 :=
  @of_decide_eq_true _ (twoLiteDec2039 13 22 10) (by decide +kernel)
def twoLiteHit2039 (x : RankRow2039) : Bool :=
  decide (x.a=13 ∧ x.b=22 ∧ (x.r=159 ∨ x.r=161 ∨ x.r=162))
theorem twoLiteSound2039 : ∀x,twoLiteHit2039 x=true→¬ExactRowGuard2039 PostDPFA2039 x := by
  intro x hit guard
  unfold twoLiteHit2039 at hit
  obtain ⟨ha,hb,hr⟩ := of_decide_eq_true hit
  have pre : box1160 done1161 pendingFA x.a x.b x.r := guard.1.1.1
  apply fa_pre_no_twoLite2039 pre
  rw [←rankHighNumeric_eq2039,←LNumeric_eq2039,ha,hb]
  rcases hr with h|h|h
  · rw [h]
    exact twoLite159_actual2039
  · rw [h]
    exact twoLite161_actual2039
  · rw [h]
    exact twoLite162_actual2039
def more2039 : List (OldSoundChecker2039 PostDPFA2039) := [⟨twoLiteHit2039,twoLiteSound2039⟩]
def noDP2039 : ExecutableDPWitness2039 := fun _=>none
def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := []
theorem bandCheck_true2039 : rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 more2039) (gridPaidChecksOr2039 paid2039) noDP2039 13 22 158 163=true := by decide +kernel
noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 22 := rankBandProofA2039 (formerOldCheckA2039 more2039) (gridPaidChecksOr2039 paid2039) noDP2039 13 22 158 163 (formerOldCheckA_sound2039 more2039) (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039
theorem rankBandCover2039 : ∀ r : Nat, 158 ≤ r → r ≤ 163 → ExactGridRowCover2039 PostDPFA2039 ⟨13,22,r⟩ := rankBandProof2039.cover
#print axioms twoLite159_actual2039
#print axioms twoLite161_actual2039
#print axioms twoLite162_actual2039
#print axioms twoLiteSound2039
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1322TwoLiteBand2039
