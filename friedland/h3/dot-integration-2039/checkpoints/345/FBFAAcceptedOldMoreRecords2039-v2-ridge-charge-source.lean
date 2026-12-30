import FBFAFormerOldPrefix2039
import FBFormerCheckedSmallBridge2039
import FBFormerBankBridge2039
import FBFormerTableBridge2039
import FinitePostDPAutoHallOldCheck2039
import FBFormerRidgeScanBridge2039
import FBFormerCharge92Bridge2039

/-! SOURCE ONLY direct use of ALREADY ACTUAL accepted old proofs.
    This is merely a reusable list; no new proof or checker evaluation.
    The existing formerOldCheckA/B prepend Hard/Flow66. Other proof records
    may be appended ONLY when their original exact soundness is actual. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def acceptedOldMoreA2039 (extra : List (OldSoundChecker2039 PostDPFA2039)) :
    List (OldSoundChecker2039 PostDPFA2039) :=
  [⟨FormerCheckedNumeric.hit2039,formerCheckedSmall_oldSoundA2039⟩,
   ⟨FormerVTableNumeric.hit2039,formerVTable_oldSoundA2039⟩,
   ⟨FormerBankNumeric.acceptsVRow2039,formerAcceptsV_oldSoundA2039⟩,
   ⟨autoHallOldCheck2039,autoHallOldCheck_soundFA2039⟩,
   ⟨FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705,formerRidgeAt1126_oldSoundA2039⟩,
   ⟨FormerCharge92Numeric.hit2039,formerCharge92_oldSoundA2039⟩] ++ extra

def acceptedOldMoreB2039 (extra : List (OldSoundChecker2039 PostDPFB2039)) :
    List (OldSoundChecker2039 PostDPFB2039) :=
  [⟨FormerCheckedNumeric.hit2039,formerCheckedSmall_oldSoundB2039⟩,
   ⟨FormerVTableNumeric.hit2039,formerVTable_oldSoundB2039⟩,
   ⟨FormerBankNumeric.acceptsVRow2039,formerAcceptsV_oldSoundB2039⟩,
   ⟨autoHallOldCheck2039,autoHallOldCheck_soundFB2039⟩,
   ⟨FormerBankNumeric.at1126Row2039 FormerRidgeNumeric.scan705,formerRidgeAt1126_oldSoundB2039⟩,
   ⟨FormerCharge92Numeric.hit2039,formerCharge92_oldSoundB2039⟩] ++ extra

-- Actual soundness needs no new lemma: formerOldCheckA_sound2039
-- (acceptedOldMoreA2039 extra) and analogous B already give it.
-- Pass these `more` lists directly to the already accepted width consumer
-- with its explicit actual paidSound + .all=true premises. No evaluation.
end RectangularH3.DotFiniteNarrow2039
