import P45RankTopScope1059
import Mathlib.Tactic.NormNum.BigOperators
open Lean Elab Command
set_option Elab.async false

/-- Recheck the exact proof term and each missing term it depends on,
using only existing accepted objects. All constants must be safe and
their type and value are checked after kernel registration. -/
partial def fiveReplayProof1059 (objects : List (String × Array ConstantInfo))
    (name : Name) : CommandElabM Unit := do
  if (← getEnv).contains name then return
  let some (path, c) := objects.findSome? fun (p, cs) =>
    (cs.find? (fun v=>v.name==name)).map (p, ·)
    | throwError "missing dependency {name}"
  for dep in c.getUsedConstantsAsSet.toList do
    unless dep==name do fiveReplayProof1059 objects dep
  x2Replay1015 path [name.toString]

run_cmd do
  let paths := [
    "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/FiveGap5NoGrouped1059.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/FiveGap5NoGroupedProfile1059.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-0812/Stage/FiveGapFiveGroupedBudget0812.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/Five510NoGroupedCompact1015.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/Five510Profile1015.olean",
    "/workspace/scratch/2ad3bf610b58/h3-root-0411/GroupedBalance/GroupedBalance0411.olean",
    "/workspace/scratch/2ad3bf610b58/h3-root-0338/ActiveRelation/ActiveCyclicInclusion0338.olean",
    "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/CyclicShiftNativeGate0338.olean",
    "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/ThirdCyclicShiftPlan102.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-0711/Stage/ActiveIntoGrouped0534.olean"]
  let objs ← paths.mapM fun p => do
    let (d, _) ← liftIO <| Lean.readModuleData ⟨p⟩
    pure (p,d.constants)
  for n in [`RectangularH3.Backwards107.five_gap5_eight_no_grouped1059,
            `RectangularH3.Backwards107.five_5_10_no_grouped1015,
            `RectangularH3.Backwards107.active_hit_implies_grouped_0534,
            `RectangularH3.Backwards107.cyclic_hit_implies_active_hit0338] do
    fiveReplayProof1059 objs n

#print axioms RectangularH3.Backwards107.five_gap5_eight_no_grouped1059
#print axioms RectangularH3.Backwards107.five_5_10_no_grouped1015
#print axioms RectangularH3.Backwards107.active_hit_implies_grouped_0534
#print axioms RectangularH3.Backwards107.cyclic_hit_implies_active_hit0338
