import Wave7Gates
import B9Scope7
import B9Band8_10_20
import B9Band8_21_55
import B9Band9_10_27

namespace RectangularH3.SubmissionWave7

theorem finite_verified : FiniteCertificate := by
  intro a b c hs h
  obtain ⟨rfl,ha|⟨ha,hl,hu⟩|⟨ha,hl,hu⟩⟩ := h
  · subst a
    exact Binary.all_grid_7_9 hs
  · subst a
    by_cases hu' : c≤20
    · exact Binary.grid_band_8_9_10_20 hs hl hu'
    · exact Binary.grid_band_8_9_21_55 hs (by omega) hu
  · subst a
    exact Binary.grid_band_9_9_10_27 hs hl hu

#print axioms finite_verified
end RectangularH3.SubmissionWave7
