import Lean

open Lean

/-- Read proof-dependency metadata. Never imports the target objects or certifies a theorem. -/
def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile (System.FilePath.mk args.head!)
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    let fields := line.splitOn "\t"
    let name := fields[0]!
    let path := System.FilePath.mk fields[1]!
    let (head, reg) ← Lean.readModuleData path
    let data ← if head.isModule then do
      let server := System.FilePath.mk (path.toString ++ ".server")
      let priv := System.FilePath.mk (path.toString ++ ".private")
      let all ← Lean.readModuleDataParts #[path, server, priv]
      pure (all.map (·.1))
      else pure #[head]
    let _ := reg
    IO.println s!"M\t{name}\t{head.isModule}\t{data.foldl (fun k d => k + d.constants.size) 0}"
    for part in data do
      for c in part.constants do
        let ty := String.intercalate "," (c.type.getUsedConstantsAsSet.toList.map toString)
        let v := match c.value? (allowOpaque := true) with
          | some e => String.intercalate "," (e.getUsedConstantsAsSet.toList.map toString)
          | none => String.intercalate "," (c.getUsedConstantsAsSet.toList.map toString)
        let kind := match c with
          | .axiomInfo _ => "axiom"
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "def"
          | .opaqueInfo _ => "opaque"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .quotInfo _ => "quot"
        IO.println s!"D\t{name}\t{c.name}\t{kind}\t{ty}\t{v}"
