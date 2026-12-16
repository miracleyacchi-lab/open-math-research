import ElevenRosterClosed27
import ElevenGapEight25
import ShortKey11_11_1

namespace RectangularH3.SubmissionWave27
open SubmissionWave15 SubmissionWave18 SubmissionWave22 SubmissionWave25

theorem eleven_all_keys27 :
    ∀ b d, (b,d) ∈ residual11 → GridSpan 11 b (b+d) (expected 11 b (b+d)) :=
  ShortBands.residual_11_11_19_iff.mpr
    (eleven_first_key.mpr (eleven_roster25.mpr eleven_roster_closed27))

/-- Every strict short third axis in the official first-axis-11 region. -/
theorem eleven_all_short27 {b c : ℕ} (hs : Strict 11 b c) (hc : c ≤ L 11 b) :
    GridSpan 11 b c (expected 11 b c) :=
  short11_filtered hs hc (fun v _ _ hm => eleven_all_keys27 v _ hm)

#print axioms eleven_all_keys27
#print axioms eleven_all_short27
end RectangularH3.SubmissionWave27
