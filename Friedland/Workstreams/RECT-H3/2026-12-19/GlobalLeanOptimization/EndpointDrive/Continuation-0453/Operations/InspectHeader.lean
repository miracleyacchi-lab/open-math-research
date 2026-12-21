import Lean

/-- Read import metadata only. These files are not imported or replayed. -/
def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile (System.FilePath.mk args.head!)
  for path in input.splitOn "\n" do
    if path.isEmpty then continue
    try
      let (data, _) ← Lean.readModuleData (System.FilePath.mk path)
      IO.println s!"{path}\t{data.isModule}\t{String.intercalate "," (data.imports.toList.map fun d => toString d.module)}"
    catch e =>
      IO.println s!"{path}\tERROR\t{e}"
