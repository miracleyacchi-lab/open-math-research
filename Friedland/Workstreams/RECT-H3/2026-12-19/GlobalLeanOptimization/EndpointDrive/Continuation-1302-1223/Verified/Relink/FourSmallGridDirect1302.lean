import FourP42FirstExcess1015
import FourB9Grid1059
import FourB9C17Grid1225
import P40ScopeReplayKernel1015
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1Valid1015.olean" ["RectangularH3.Backwards107.generalFirstExcessHit1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Cut/GeneralS1CutP421015.olean" ["RectangularH3.Backwards107.scopeAfterGeneralFirstExcess1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1ShortValid1015.olean" ["RectangularH3.Backwards107.generalFirstExcessShortHit1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1ShortCut/GeneralS1ShortCutP431015.olean" ["RectangularH3.Backwards107.scopeAfterGeneralFirstExcessShort1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/FirstDeficitFullCapacity1059.olean" ["RectangularH3.Backwards107.generalFirstExcessAllHit1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1059/FirstDeficitAllCut/FirstDeficitAllCutP441059.olean" ["RectangularH3.Backwards107.scopeAfterFirstDeficitAll1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-early-1059/BalancedAll1059.olean" ["RectangularH3.Backwards107.balancedVariableHit1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedCut/BalancedCutP451059.olean" ["RectangularH3.Backwards107.scopeAfterBalancedVariable1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510Valid1059.olean" ["RectangularH3.Backwards107.five510Hit1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1059/Five510Cut/Five510CutP461059.olean" ["RectangularH3.Backwards107.scopeAfterFive5101059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-early-1140-1223/BalancedExact1140.olean" ["RectangularH3.Backwards107.balancedExactHit1140"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactCut/BalancedExactCutP471140.olean" ["RectangularH3.Backwards107.scopeAfterBalancedExact1140"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r7/FourB9Valid1059.olean" ["RectangularH3.Backwards107.fourB9C15MultirowHit1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1140/FourB9Cut/FourB9CutP481140.olean" ["RectangularH3.Backwards107.scopeAfterFourB9C151140"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1140/Stage/FiveM18Valid1140.olean" ["RectangularH3.Backwards107.fiveM18Hit1140"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1140/FiveM18Cut/FiveM18CutP491140.olean" ["RectangularH3.Backwards107.scopeAfterFiveM181140"]
namespace RectangularH3.Backwards107
theorem four_p50_small_grid_direct1302 {b c : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFiveM181140 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c)) (hb : b<10) :
    GridSpan 4 b c (expected 4 b c) := by
  have h42 : scopeAfterFourFirstExcessShort1015 4 b c := hp.1.1.1.1.1.1.1.1
  rcases four_p42_small_top1015 hs h42 htop hb with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [show expected 4 9 15=21 by decide +kernel]
    exact RectangularH3.Four.Multirow.grid_four_b9_c15_multirow1059
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [show expected 4 9 17=22 by decide +kernel]
    exact RectangularH3.Four.Multirow.grid_four_b9_c17_multirow1225
#print axioms four_p50_small_grid_direct1302
end RectangularH3.Backwards107
