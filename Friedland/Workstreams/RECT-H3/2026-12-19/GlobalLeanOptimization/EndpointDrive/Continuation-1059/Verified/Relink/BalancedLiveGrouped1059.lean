import FiveGap5ScopeGrouped1059
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let path := "/workspace/scratch/2ad3bf610b58/h3-early-1059/OldGroupedBudget1059.olean"
  let (d, _) ← liftIO <| Lean.readModuleData ⟨path⟩
  fiveReplayProof1059 [(path,d.constants)] `RectangularH3.Backwards107.old_grouped_packet_budget1059

namespace RectangularH3.Backwards107

theorem balanced_candidate_no_092_1059 : ¬ activeGroupedHit0411 7 157346 157452 := by
  intro h
  have hB := old_grouped_packet_budget1059 (K:=53) (by decide : 157346<157452)
    (by decide : 2*53≤157452-157346+1) h
  have hr : expected 7 157346 157452=550888 := by decide +kernel
  rw [hr] at hB
  omega

theorem balanced_candidate_no_091_1059 : ¬ activePermutationHit0338 7 157346 157452 :=
  fun h=>balanced_candidate_no_092_1059 (active_hit_implies_grouped_0534 h)

theorem balanced_candidate_no_090_1059 : ¬ cyclicShiftNativeHit0338 7 157346 157452 :=
  fun h=>balanced_candidate_no_091_1059 (cyclic_hit_implies_active_hit0338 (by constructor <;> decide +kernel) h)

#print axioms balanced_candidate_no_092_1059
#print axioms balanced_candidate_no_091_1059
#print axioms balanced_candidate_no_090_1059
end RectangularH3.Backwards107
