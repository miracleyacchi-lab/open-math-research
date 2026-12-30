import Lean.Environment
open Lean
public unsafe def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "need one exact olean")
  let (md, reg) ← readModuleData ⟨file⟩
  let _keep := [reg]
  let _roots := ["Box193", "Q193", "literalFiniteWindow0031", "unmetBox", "Checked60.B", "Checked52.B", "Checked47.B", "Unified93.fb", "Charge101", "Checked"]
  for ci in md.constants do
    let name := ci.name.toString
    if name.startsWith "RectangularH3." then
      match ci with
      | .defnInfo d => IO.println s!"DEF {name}\nTYPE {d.type}\nVALUE {d.value}\n"
      | _ => pure ()
