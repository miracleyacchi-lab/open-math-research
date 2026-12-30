import FBPostDPOldChecksOr2039
import FBFormerHardBridge2039
import FBFormerFlowBridge2039

/-! SOURCE-ONLY composition of actually accepted original old checkers.
    The prefix contains no unproved witness or candidate-membership claim.
    Extra checkers must carry the same exact original guard contradiction. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def formerOldPrefixA2039 : List (OldSoundChecker2039 PostDPFA2039) :=
  [⟨FormerHardNumeric.hit2039,formerHard_oldSound2039 (B:=PostDPFA2039)⟩,
   ⟨FormerFlowNumeric.hit2039,formerFlow_oldSoundA2039⟩]

def formerOldPrefixB2039 : List (OldSoundChecker2039 PostDPFB2039) :=
  [⟨FormerHardNumeric.hit2039,formerHard_oldSound2039 (B:=PostDPFB2039)⟩,
   ⟨FormerFlowNumeric.hit2039,formerFlow_oldSoundB2039⟩]

def formerOldCheckA2039 (more : List (OldSoundChecker2039 PostDPFA2039))
    (x : RankRow2039) : Bool :=
  oldChecksOr2039 (formerOldPrefixA2039++more) x

def formerOldCheckB2039 (more : List (OldSoundChecker2039 PostDPFB2039))
    (x : RankRow2039) : Bool :=
  oldChecksOr2039 (formerOldPrefixB2039++more) x

theorem formerOldCheckA_sound2039 (more : List (OldSoundChecker2039 PostDPFA2039)) :
    ∀ x, formerOldCheckA2039 more x=true → ¬ExactRowGuard2039 PostDPFA2039 x :=
  oldChecksOr_sound2039 (formerOldPrefixA2039++more)

theorem formerOldCheckB_sound2039 (more : List (OldSoundChecker2039 PostDPFB2039)) :
    ∀ x, formerOldCheckB2039 more x=true → ¬ExactRowGuard2039 PostDPFB2039 x :=
  oldChecksOr_sound2039 (formerOldPrefixB2039++more)

#print axioms formerOldCheckA_sound2039
#print axioms formerOldCheckB_sound2039
end RectangularH3.DotFiniteNarrow2039
