import MidColorResidual
import FifthGapThreeComplete

namespace RectangularH3.SubmissionWave25
open RectangularH3.OneSided.Many

def KnownCoverage25 (a b c : ℕ) : Prop :=
  (a,b,c)∈Packet.Color.selected24 ∨ Fifth.CoversFiveResidues a b c

theorem known_coverage_grid25 (a b c : ℕ) (h : KnownCoverage25 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h
  · exact Packet.Color.selected_grid24 a b c h
  · exact Fifth.five_residue_grid h

#print axioms known_coverage_grid25
end RectangularH3.SubmissionWave25
