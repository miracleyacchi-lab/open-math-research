import Wave7Gates
import ReadyShortProof

namespace RectangularH3.SubmissionWave7

theorem short_verified : ShortCertificate := by
  intro a b c hs h
  obtain ⟨rfl,⟨rfl,hp⟩|⟨rfl,he⟩⟩ := h
  · exact ShortPlateau.every_odd_seven_gap_three hs.ordered₁ hp
  · exact ShortPlateau.every_eight_gap_three_easy hs.ordered₁ he

#print axioms short_verified
end RectangularH3.SubmissionWave7
