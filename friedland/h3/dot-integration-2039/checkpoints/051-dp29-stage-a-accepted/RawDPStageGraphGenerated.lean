import Lean.Environment
open Lean
/-- Actual selected declaration dependency and private-normalization census, no target import. -/
def lines (p : String) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (· != "")
def kind : ConstantInfo → String
| .axiomInfo _ => "axiom"
| .defnInfo _ => "def"
| .thmInfo _ => "theorem"
| .opaqueInfo _ => "opaque"
| .quotInfo _ => "quot"
| .inductInfo _ => "inductive"
| .ctorInfo _ => "ctor"
| .recInfo _ => "recursor"
def main (args : List String) : IO Unit := do
  let [namesFile,providersFile] := args | throw (IO.userError "chosen names and exact providers required")
  let names := (← lines namesFile).map String.toName
  let mut selected : NameSet := {}
  for n in names do selected:=selected.insert n
  let paths ← lines providersFile
  let mut db : Std.HashMap Name (ConstantInfo × String) := {}
  let mut regions := []
  let mut extraGen : NameSet := {}
  for p in paths do
    let (m,r) ← readModuleData ⟨p⟩
    regions:=r::regions
    for ci in m.constants do
      if selected.contains ci.name && !db.contains ci.name then db:=db.insert ci.name (ci,p)
      if !selected.contains ci.name && !extraGen.contains ci.name then
        let parent := match ci with
          | .ctorInfo v => if selected.contains v.induct then some v.induct else none
          | .recInfo v => v.all.find? (fun j => selected.contains j)
          | _ => none
        if let some j := parent then
          extraGen := extraGen.insert ci.name
          IO.println s!"GEN\t{ci.name}\t{privateToUserName ci.name}\t{j}\t{kind ci}"
  let _keep := regions
  unless db.size==selected.size do throw (IO.userError s!"selected DB mismatch {db.size}/{selected.size}")
  for n in names do
    let some (ci,p) := db[n]? | throw (IO.userError s!"missing selected {n}")
    IO.println s!"NODE\t{n}\t{privateToUserName n}\t{kind ci}\t{p}"
    let mut deps := ci.getUsedConstantsAsSet
    let mut fam : NameSet := {}
    match ci with
    | .inductInfo v =>
      for j in v.all do
        fam:=fam.insert j
        if let some (.inductInfo t,_) := db[j]? then
          for k in t.ctors do
            fam:=fam.insert k
            if let some (ct,_) := db[k]? then
              for x in ct.type.getUsedConstants do deps:=deps.insert x
          for x in t.type.getUsedConstants do deps:=deps.insert x
    | .ctorInfo v => fam:=fam.insert v.induct
    | .recInfo v => for j in v.all do fam:=fam.insert j
    | _ => pure ()
    for d in deps do if d != n && selected.contains d then IO.println s!"EDGE\t{n}\t{d}"
    for d in fam do if d != n && selected.contains d then IO.println s!"FAMILY\t{n}\t{d}"
  IO.println s!"COUNT\t{db.size}"
