import FiveGap5ScopeGrouped1059
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let paths := [
    "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/FiveS1NoGrouped1059.olean",
    "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/FiveS1NoGroupedProfile1059.olean"]
  let objs ← paths.mapM fun p => do
    let (d, _) ← liftIO <| Lean.readModuleData ⟨p⟩
    pure (p,d.constants)
  fiveReplayProof1059 objs `RectangularH3.Backwards107.five_first_excess_no_grouped1059
#print axioms RectangularH3.Backwards107.five_first_excess_no_grouped1059
