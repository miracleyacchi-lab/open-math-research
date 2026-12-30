import Lean.Environment
import Lean.Data.Json
open Lean
public unsafe def main (args : List String) : IO Unit := do
  let file :: keys := args | throw (IO.userError "need exact olean and suffixes")
  let (md, reg) ← readModuleData ⟨file⟩
  let _keep := [reg]
  let mut n := 0
  for ci in md.constants do
    let name := ci.name.toString
    if keys.any (fun k => name.endsWith k) then
      n := n + 1
      IO.println s!"NAME {name}\nTYPE {ci.type}"
      match ci with
      | .defnInfo d => IO.println s!"DEF {d.value}\n"
      | _ => IO.println "NON-DEF\n"
  IO.println s!"MATCHES {n}"
