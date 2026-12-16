import Wave7Gates
import Wave14ReadyEight
import ShortSevenOutside

namespace RectangularH3.SubmissionWave14

/-- Identical scope to the prior certified short route. The a=7 branch
reuses the one canonical cached seed definition, avoiding duplicate constants. -/
theorem knownShort : SubmissionWave7.ShortCertificate := by
  intro a b c hs h
  obtain ⟨rfl,⟨rfl,_⟩|⟨rfl,he⟩⟩ := h
  · apply G59.short_first_le_seven_off_two_tails hs (by decide)
    · unfold L; omega
    · intro _
      unfold G59.sevenPendingTails
      omega
  · exact ShortPlateau.every_eight_gap_three_easy hs.ordered₁ he

#print axioms knownShort
end RectangularH3.SubmissionWave14
