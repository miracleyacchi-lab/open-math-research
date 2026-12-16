import ElevenResidualSix27
import AopGrid11D27

namespace RectangularH3.SubmissionWave27
open SubmissionWave26

/-- All of the prior short-axis A11 keys have actual integer-grid witnesses. -/
theorem eleven_roster_closed27 (b d : ℕ) (h : (b,d) ∈ elevenPriorLite26) :
    GridSpan 11 b (b+d) (expected 11 b (b+d)) :=
  (eleven_six_iff27.mpr eleven_checkedD27) b d h

#print axioms eleven_roster_closed27
end RectangularH3.SubmissionWave27
