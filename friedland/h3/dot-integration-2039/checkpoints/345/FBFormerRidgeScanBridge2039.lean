import FBFormerRidgeScanNumeric2039
import FBFormerBankBridge2039

/-! SOURCE ONLY: exact actual selected proof of original scan705 semantics
    and reuse of original paid1127 exclusion in the two post-DP scopes.
    No bank geometry proof or candidate evaluation is needed. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerRidgeTwoTests_eq2039 : FormerRidgeNumeric.twoTests = V24U2.twoTests := rfl

/-- One-sided semantic soundness suffices for the old paid1127 guard;
    this proof is independent of the representation of Decidable instances. -/
theorem formerRidgeScan_sound2039 : ∀ l e c r j,
    FormerRidgeNumeric.scan705 l e c r j=true → Upper.Ridge.scan705 l e c r j=true := by
  intro l e c r j h
  unfold FormerRidgeNumeric.scan705 at h
  unfold Upper.Ridge.scan705
  apply List.all_eq_true.mpr
  intro w hw
  have t := List.all_eq_true.mp h w hw
  have p := of_decide_eq_true t
  rw [formerRidgeTwoTests_eq2039,wideChargeNumeric_eq2039] at p
  -- Selected declaration replay preserves the original constant but not
  -- its instance attribute. Supply the actual original instance explicitly.
  exact @decide_eq_true _
    (V24U2.instDecidableTwoTests e c r w (Upper.Ridge.charge705 l j w)) p

theorem formerRidgeAt1126_oldSoundA2039 :
    ∀ x, FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705 x=true →
      ¬ExactRowGuard2039 PostDPFA2039 x :=
  formerAt1126_oldSoundA2039 FormerRidgeNumeric.scan705 formerRidgeScan_sound2039

theorem formerRidgeAt1126_oldSoundB2039 :
    ∀ x, FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705 x=true →
      ¬ExactRowGuard2039 PostDPFB2039 x :=
  formerAt1126_oldSoundB2039 FormerRidgeNumeric.scan705 formerRidgeScan_sound2039

#print axioms formerRidgeTwoTests_eq2039
#print axioms formerRidgeScan_sound2039
#print axioms formerRidgeAt1126_oldSoundA2039
#print axioms formerRidgeAt1126_oldSoundB2039
end RectangularH3.DotFiniteNarrow2039
