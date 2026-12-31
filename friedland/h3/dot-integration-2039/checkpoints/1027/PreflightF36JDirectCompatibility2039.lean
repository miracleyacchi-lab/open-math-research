import Lean.Environment
open Lean

/-! SOURCE ONLY actual import preflight for future exact selected stage.
No raw provider read, addDecl, target proof replay or new theorem. Every
external name and prior actual terminal must be present, every selected and
generated name absent, exact within-stage normalized names distinct. -/

def lines (p : String) : IO (List String) := do
  return ((←IO.FS.readFile p).splitOn "\n").filter (· != "")

def allowedImport (n : Name) : Bool :=
  [`Mathlib,`Lean,`Init,`Std,`Batteries,`Aesop,`Qq,`Plausible,`Cli,`ProofWidgets,`ImportGraph,`LeanSearchClient].any (fun x=>x.isPrefixOf n) ||
  (n.toString.startsWith "SelectedActual" || n == `FA1313CurrentFPartialTrimFinal36_2039)

def nameSet (items : List String) : IO NameSet := do
  let mut s : NameSet := {}
  for x in items do
    let n:=x.toName
    if s.contains n then throw (IO.userError s!"duplicate exact input {n}")
    s:=s.insert n
  return s

def main (args : List String) : IO Unit := do
  let [importsFile,externalFile,selectedFile,extraFile,baseFile] := args |
    throw (IO.userError "need exact import/external/new/generated/base name lists")
  let imports ← lines importsFile
  let ext ← lines externalFile
  let selected ← lines selectedFile
  let extra ← lines extraFile
  let terminals ← lines baseFile
  let new ← nameSet (selected++extra)
  let _ ← nameSet imports
  let _ ← nameSet ext
  let prior ← nameSet terminals
  if imports.isEmpty || selected.isEmpty then throw (IO.userError "empty exact selected input")
  let mut normalized : NameSet := {}
  for n in new do
    if prior.contains n then throw (IO.userError s!"planned new/prior overlap {n}")
    let t:=privateToUserName n
    if normalized.contains t then throw (IO.userError s!"normalized stage collision {n}")
    normalized:=normalized.insert t
  let mut deps : Array Import := #[]
  for s in imports do
    let n:=s.toName
    unless allowedImport n do throw (IO.userError s!"unapproved import {s}")
    deps:=deps.push {module:=n}
  initSearchPath (← findSysroot)
  let env ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  let mut missingExt : List String := []
  let mut already : List String := []
  let mut missingBase : List String := []
  for n in ext do unless env.contains n.toName do missingExt:=n::missingExt
  for n in selected++extra do if env.contains n.toName then already:=n::already
  for n in terminals do unless env.contains n.toName do missingBase:=n::missingBase
  IO.println s!"EXTERNAL_ACTUAL\ttotal={ext.length}\tpresent={ext.length-missingExt.length}\tmissing={missingExt.length}"
  IO.println s!"NEW_ACTUAL_ABSENT\ttotal={new.size}\tabsent={new.size-already.length}\talready={already.length}"
  IO.println s!"BASE_ACTUAL\ttotal={terminals.length}\tpresent={terminals.length-missingBase.length}\tmissing={missingBase.length}"
  for n in missingExt.reverse do IO.println s!"EXTERNAL_MISSING\t{n}"
  for n in already.reverse do IO.println s!"NEW_ALREADY_PRESENT\t{n}"
  for n in missingBase.reverse do IO.println s!"BASE_MISSING\t{n}"
  unless missingExt.isEmpty && already.isEmpty && missingBase.isEmpty do throw (IO.userError "preflight mismatch: no declaration replay")
  IO.println s!"ACTUAL_IMPORTED_PREFLIGHT_PASS normalized_unique={normalized.size}; NO_REPLAY"
