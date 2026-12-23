import Lean.Elab.Command
import Lean.AddDecl
import Lean.Util.FoldConsts
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-xinput-0615/ActualFullOverlay/X2ActualMarkedShortBudget0450.olean"⟩
  let name := `RectangularH3.X2.MarkedShortBudget0450
  let some (.inductInfo info) := d.constants.find? (·.name == name)
    | throwError "original inductive not present"
  unless info.all == [name] && info.numNested == 0 && !info.isUnsafe do
    throwError "unsupported inductive form"
  let ctors ← info.ctors.mapM (fun n => do
    let some (.ctorInfo c) := d.constants.find? (·.name == n)
      | throwError "original constructor absent"
    pure ({name := c.name, type := c.type} : Constructor))
  liftCoreM <| Lean.addDecl (.inductDecl info.levelParams info.numParams [{name := info.name, type := info.type, ctors := ctors}] false)
  let some (.inductInfo info') := (← getEnv).find? name
    | throwError "no checked inductive"
  unless info.name == info'.name && info.levelParams == info'.levelParams && info.type == info'.type && info.numParams == info'.numParams && info.numIndices == info'.numIndices && info.all == info'.all && info.ctors == info'.ctors && info.numNested == info'.numNested && info.isRec == info'.isRec && info.isUnsafe == info'.isUnsafe && info.isReflexive == info'.isReflexive do throwError "different checked inductive metadata"
  for n in info.ctors do
    let some (.ctorInfo orig) := d.constants.find? (·.name == n)
      | throwError "missing original constructor"
    let some (.ctorInfo checked) := (← getEnv).find? n
      | throwError "missing checked constructor"
    unless orig == checked do throwError "different constructor metadata"
  for c in d.constants do
    match c with
    | .recInfo orig =>
      if orig.all.contains name then
        let some (.recInfo checked) := (← getEnv).find? orig.name
          | throwError "missing checked recursor"
        unless orig == checked do throwError "different recursor metadata"
    | _ => pure ()
  let _ := reg
#print axioms RectangularH3.X2.MarkedShortBudget0450
