import Lean.Environment
open Lean
/-- Record additional actual serialized non-RectangularH3 declaration names in project objects; no target import. -/
def main (args : List String) : IO Unit := do
  let [pathFile] := args | throw (IO.userError "exact paths file required")
  let ps := ((← IO.FS.readFile pathFile).splitOn "\n").filter (· != "")
  for p in ps do
    let (m,_r) ← readModuleData ⟨p⟩
    IO.println ("FILE\t"++p)
    for ci in m.constants do
      if !(`RectangularH3).isPrefixOf ci.name then
        IO.println ("DECL\t"++ci.name.toString)
