import Lean

/- Header-only traversal of the package side of the P38 replay closure.
   This does not elaborate any P37/P38 theorem or independently check a proof. -/
def main (args : List String) : IO UInt32 := do
  let [pathFile, rootFile] := args | throw (IO.userError "usage: PackageClosure StandardPath roots.txt")
  let dirs := ((← IO.FS.readFile pathFile).trimAscii.toString.splitOn ":").map System.FilePath.mk
  let roots := ((← IO.FS.readFile rootFile).splitOn "\n").filter (!·.isEmpty)
  let mut todo := roots.toArray
  let mut seen : Std.HashSet String := {}
  let mut missing := false
  let mut k := 0
  while k < todo.size do
    let name := todo[k]!
    k := k + 1
    if seen.contains name then continue
    seen := seen.insert name
    let rel := (System.FilePath.mk (String.intercalate "/" (name.splitOn "."))).addExtension "olean"
    let mut path? := none
    for d in dirs do
      let p := d / rel
      if ← p.pathExists then
        path? := some p
        break
    if let some p := path? then
      try
        let (h, _) ← Lean.readModuleData p
        let deps := h.imports.toList.map fun i => toString i.module
        IO.println s!"{name}\tOK\t{p}\t{String.intercalate "," deps}"
        for dep in deps do
          if !seen.contains dep then todo := todo.push dep
      catch e =>
        missing := true
        IO.println s!"{name}\tERROR\t{p}\t{e}"
    else
      missing := true
      IO.println s!"{name}\tMISSING\t\t"
  return if missing then 3 else 0
