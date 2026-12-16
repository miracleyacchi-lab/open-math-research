import Wave8Cases
import B9Band9_28_35

namespace RectangularH3.SubmissionWave8

theorem added_verified : AddedCertificate := by
  intro a b c hs hh
  obtain ⟨rfl,rfl,hl,hu⟩ := hh
  exact Binary.grid_band_9_9_28_35 hs hl hu

#print axioms added_verified
end RectangularH3.SubmissionWave8
