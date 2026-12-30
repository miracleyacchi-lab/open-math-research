import Lean.Environment
open Lean

/-! SOURCE-ONLY actual selected environment import preflight. No raw proof
    replay, addDecl, or new theorem. All external names, exact 14 accepted
    terminals, and absence of selected/generated new names are mandatory. -/
def lines (p : String) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (· != "")

def allowedImport (s : String) : Bool :=
  s == "SelectedActualDP29Core2039" || s == "Init" || s == "Std" ||
    s.startsWith "Mathlib." || s.startsWith "Lean." || s.startsWith "Init." || s.startsWith "Std."

def main (args : List String) : IO Unit := do
  let [importsFile,externalFile,selectedFile,extraFile,baseFile] := args |
    throw (IO.userError "need exact import, external, selected, generated-extra, base-terminal lists")
  let imports ← lines importsFile
  let ext ← lines externalFile
  let selected ← lines selectedFile
  let extra ← lines extraFile
  let terminals ← lines baseFile
  unless ext.length == 1050 && selected.length == 771 && extra.length == 2 && terminals.length == 14 do
    throw (IO.userError "exact preflight input counts mismatch")
  let mut deps : Array Import := #[]
  for s in imports do
    unless allowedImport s do throw (IO.userError s!"unapproved import {s}")
    deps := deps.push {module:=s.toName}
  initSearchPath (← findSysroot)
  let env ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  let mut missingExt : List String := []
  let mut already : List String := []
  let mut missingBase : List String := []
  for n in ext do unless env.contains n.toName do missingExt := n::missingExt
  for n in selected++extra do if env.contains n.toName then already := n::already
  for n in terminals do unless env.contains n.toName do missingBase := n::missingBase
  IO.println s!"EXTERNAL_ACTUAL\ttotal={ext.length}\tpresent={ext.length-missingExt.length}\tmissing={missingExt.length}"
  IO.println s!"NEW_ACTUAL_ABSENT\ttotal={selected.length+extra.length}\tabsent={selected.length+extra.length-already.length}\talready={already.length}"
  IO.println s!"BASE_ACTUAL\ttotal={terminals.length}\tpresent={terminals.length-missingBase.length}\tmissing={missingBase.length}"
  for n in missingExt.reverse do IO.println s!"EXTERNAL_MISSING\t{n}"
  for n in already.reverse do IO.println s!"NEW_ALREADY_PRESENT\t{n}"
  for n in missingBase.reverse do IO.println s!"BASE_MISSING\t{n}"
  unless missingExt.isEmpty && already.isEmpty && missingBase.isEmpty do throw (IO.userError "preflight mismatch: no declaration replay")
  IO.println "ACTUAL_IMPORTED_PREFLIGHT_PASS; NO_REPLAY"
