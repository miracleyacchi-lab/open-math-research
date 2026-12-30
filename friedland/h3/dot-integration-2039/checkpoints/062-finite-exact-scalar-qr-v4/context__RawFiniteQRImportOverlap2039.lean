import Lean.Environment
open Lean
def main (args : List String) : IO Unit := do
  let [f,paths] := args | throw (IO.userError "need accepted base path and exact QR project provider list")
  let (m,_r) ← readModuleData ⟨f⟩
  let mut names : Std.HashSet Name := {}
  for ci in m.constants do names := names.insert ci.name
  let files := ((← IO.FS.readFile paths).splitOn "\n").filter (· != "")
  let mut seen : Std.HashSet Name := {}
  let mut count := 0
  for p in files do
    let (m,_s) ← readModuleData ⟨p⟩
    for ci in m.constants do
      if names.contains ci.name then throw (IO.userError s!"imported F name overlap {ci.name} {p}")
      if seen.contains ci.name then throw (IO.userError s!"duplicate QR name {ci.name} {p}")
      seen := seen.insert ci.name
      count := count+1
    IO.println s!"QR PROVIDER {p} declarations={m.constants.size}"
  IO.println s!"ZERO project-name overlaps {files.length} providers {count} declarations versus accepted F {names.size}; actual import verification still required"
