import Plateau
import Lean.Elab.Command
import Lean.AddDecl
import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

/- Reconstruct the actual proof and its local proof auxiliaries as new
kernel-checked declarations, never import the original module or admit data. -/
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData
    ⟨"/workspace/scratch/2ad3bf610b58/h3-root-0013/FirstSixRoute/FirstSixRoute0013.olean"⟩
  let names := d.constants.map (·.name)
  let mut remaining := d.constants
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
        let dec : Declaration ← match c with
          | .thmInfo info => pure (.thmDecl info)
          | .defnInfo info => pure (.defnDecl info)
          | .opaqueInfo info => pure (.opaqueDecl info)
          | _ => throwError "unexpected declaration kind for {c.name}, no axioms"
        liftCoreM <| Lean.addDecl dec
      else next := next.push c
    if next.size == remaining.size then
      throwError "missing kernel dependencies for {next.map (·.name)}"
    remaining := next
  let _ := reg
  logInfo m!"all {names.size} original declarations kernel-added"
#print axioms RectangularH3.first_six_routes0013
