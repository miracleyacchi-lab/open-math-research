import FiveGap5ScopeGrouped1059
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let path := "/workspace/scratch/2ad3bf610b58/h3-early-1059/OldGroupedBudget1059.olean"
  let (d, _) ← liftIO <| Lean.readModuleData ⟨path⟩
  fiveReplayProof1059 [(path,d.constants)] `RectangularH3.Backwards107.old_grouped_packet_budget1059

namespace RectangularH3.Backwards107

theorem exact_candidate_no_092_1140 : ¬ activeGroupedHit0411 7 93312 93418 := by
  intro h
  have hB := old_grouped_packet_budget1059 (K:=53) (by decide : 93312<93418)
    (by decide : 2*53≤93418-93312+1) h
  have hr : expected 7 93312 93418=326769 := by decide +kernel
  rw [hr] at hB
  omega

theorem exact_candidate_no_091_1140 : ¬ activePermutationHit0338 7 93312 93418 :=
  fun h=>exact_candidate_no_092_1140 (active_hit_implies_grouped_0534 h)

theorem exact_candidate_no_090_1140 : ¬ cyclicShiftNativeHit0338 7 93312 93418 :=
  fun h=>exact_candidate_no_091_1140 (cyclic_hit_implies_active_hit0338 (by constructor <;> decide +kernel) h)

#print axioms exact_candidate_no_092_1140
#print axioms exact_candidate_no_091_1140
#print axioms exact_candidate_no_090_1140
end RectangularH3.Backwards107
