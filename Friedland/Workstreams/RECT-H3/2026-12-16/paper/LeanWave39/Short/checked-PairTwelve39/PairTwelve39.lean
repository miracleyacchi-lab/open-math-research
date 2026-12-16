import PairAtoms39
import ShortTwelveTails39

/-! Every strict short twelve-row case, without parity, width, list
membership, or residual GridSpan premises. -/
namespace RectangularH3.SubmissionWave39
open Split26.Pair39

theorem twelve_all_short {b c : ℕ} (hs : Strict 12 b c) (hc : c ≤ L 12 b) :
    GridSpan 12 b c (expected 12 b c) :=
  twelve_short_local hs hc (fun _ _ _ => paired_grid_120) (fun _ _ _ => paired_grid_139)

#print axioms twelve_all_short
end RectangularH3.SubmissionWave39
