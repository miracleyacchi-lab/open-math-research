import Lean.Environment
open Lean
/-- Stream exact raw names to locate only requested missing declarations;
never import the project modules or retain all raw module contents. -/
def lines (p : String) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (· != "")
def main (args : List String) : IO Unit := do
  let [namesFile,pathsFile] := args | throw (IO.userError "need exact missing names and ordered candidate provider paths")
  let names ← lines namesFile
  let paths ← lines pathsFile
  let mut missing : Std.HashSet String := {}
  for n in names do missing := missing.insert n
  let mut count : Nat := 0
  for p in paths do
    if missing.isEmpty then break
    let (m,_r) ← readModuleData ⟨p⟩
    count := count+1
    for ci in m.constants do
      let n := ci.name.toString
      if missing.contains n then
        IO.println s!"FOUND\t{n}\t{p}"
        missing := missing.erase n
  for n in missing do IO.println s!"NOTFOUND\t{n}"
  IO.println s!"SCANNED\t{count}\tremaining={missing.size}"
