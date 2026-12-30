import Lean.Environment
open Lean

/-! SOURCE ONLY small readModuleData exact root inspection. No importModules,
no kernel replay, no reconstructed declarations. Exact types/level params
and used constants only by default; optional raw value display requires a
separate ordered authorization and preserves original object bytes. -/
def jdLines2039 (p : String) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (· != "")

def jdKind2039 : ConstantInfo → String
| .axiomInfo _ => "axiom"
| .defnInfo _ => "def"
| .thmInfo _ => "theorem"
| .opaqueInfo _ => "opaque"
| .quotInfo _ => "quot"
| .inductInfo _ => "inductive"
| .ctorInfo _ => "ctor"
| .recInfo _ => "recursor"

public unsafe def main (args : List String) : IO Unit := do
  let [tsv, workspace, mode] := args |
    throw (IO.userError "need exact root-provider TSV, workspace, types-deps or values")
  unless mode == "types-deps" || mode == "values" do
    throw (IO.userError "invalid mode")
  let mut requested : Std.HashMap String (List Name) := {}
  let mut seen : NameSet := {}
  let mut wanted : Nat := 0
  for row in ← jdLines2039 tsv do
    let [name, rel] := row.splitOn "\t" |
      throw (IO.userError "bad exact root-provider row")
    let key := name.toName
    if seen.contains key then throw (IO.userError s!"duplicate exact root {key}")
    seen := seen.insert key
    wanted := wanted + 1
    requested := requested.insert rel (key :: (requested[rel]?.getD []))
  let mut count : Nat := 0
  for (rel, names) in requested.toList do
    let path := workspace ++ "/" ++ rel
    let (md,rg) ← readModuleData ⟨path⟩
    let _keep := [rg]
    IO.println s!"HEADER\t{path}\t{String.intercalate "," (md.imports.toList.map fun i=>i.module.toString)}"
    let mut present : NameSet := {}
    for ci in md.constants do
      if names.contains ci.name then
        present := present.insert ci.name
        count := count+1
        IO.println s!"ROOT\t{ci.name}\t{path}\t{jdKind2039 ci}"
        IO.println s!"LEVELS\t{ci.name}\t{repr ci.levelParams}"
        IO.println s!"TYPE\t{ci.name}\t{ci.type}"
        for dep in ci.getUsedConstantsAsSet do
          if dep != ci.name then IO.println s!"DEP\t{ci.name}\t{dep}"
        if mode == "values" then
          match ci with
          | .defnInfo x => IO.println s!"RAW_VALUE\t{ci.name}\t{x.value}"
          | .thmInfo x => IO.println s!"RAW_VALUE\t{ci.name}\t{x.value}"
          | .opaqueInfo x => IO.println s!"RAW_VALUE\t{ci.name}\t{x.value}"
          | _ => IO.println s!"NON_VALUE\t{ci.name}"
    for name in names do
      unless present.contains name do throw (IO.userError s!"exact root missing {name}")
  unless count == wanted do throw (IO.userError s!"wrong exact root count {count}/{wanted}")
  IO.println s!"EXACT_ROOT_INSPECTION\t{count}\tNO_IMPORT_OR_REPLAY"
