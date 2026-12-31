import Lean.Environment
open Lean
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "selected names file needed")
  for line in (← IO.FS.readFile file).splitOn "\n" do
    unless line.isEmpty do
      let n := line.toName
      IO.println s!"{n}\t{privateToUserName n}"
