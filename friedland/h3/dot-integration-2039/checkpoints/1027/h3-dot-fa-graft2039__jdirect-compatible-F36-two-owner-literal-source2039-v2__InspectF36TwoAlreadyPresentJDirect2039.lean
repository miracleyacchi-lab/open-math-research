import Lean.Environment
open Lean

/-! SOURCE-ONLY raw terminal identity compare. One accepted DP stage per
    invocation, only exact reached original providers. No project import or replay. -/
abbrev DB := Std.HashMap Name (ConstantInfo × String)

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

/-- Compare literal raw AST and level parameters, INCLUDING theorem values.
    Proof irrelevance is not silently used to excuse a mismatch in this audit. -/
def literalSame (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type &&
  (match a,b with
  | .defnInfo x,.defnInfo y => x.value == y.value
  | .thmInfo x,.thmInfo y => x.value == y.value
  | .opaqueInfo x,.opaqueInfo y => x.value == y.value
  | .axiomInfo _,.axiomInfo _ => true
  | .quotInfo _,.quotInfo _ => true
  | .inductInfo x,.inductInfo y => x.all == y.all && x.ctors == y.ctors && x.numParams == y.numParams && x.numIndices == y.numIndices
  | .ctorInfo x,.ctorInfo y => x.induct == y.induct && x.numParams == y.numParams && x.numFields == y.numFields
  | .recInfo x,.recInfo y => x.all == y.all
  | _,_ => false)

def mismatchTag (a b : ConstantInfo) : String :=
  if a.levelParams != b.levelParams then "LEVEL_MISMATCH"
  else if a.type != b.type then "TYPE_AST_MISMATCH"
  else if kind a != kind b then "KIND_MISMATCH"
  else if !literalSame a b then "VALUE_OR_FAMILY_MISMATCH"
  else "EXACT_LITERAL"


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


/-! Read-only current actual imported declaration owner and literal raw
level/type/value comparison. No addDecl or proof replay. -/
def main (args : List String) : IO Unit := do
  let [importsFile,mapFile,externalFile,selectedFile,baseFile] := args |
    throw (IO.userError "need exact import/map/external/new/base files")
  let imports ← lines importsFile
  let rows ← lines mapFile
  let ext ← lines externalFile
  let selected ← lines selectedFile
  let terminals ← lines baseFile
  let new ← nameSet selected
  let prior ← nameSet terminals
  let _ ← nameSet imports
  let _ ← nameSet ext
  let mut normalized : NameSet := {}
  for n in new do
    if prior.contains n then throw (IO.userError s!"new/prior overlap {n}")
    let t:=privateToUserName n
    if normalized.contains t then throw (IO.userError s!"normalized collision {n}")
    normalized:=normalized.insert t
  let mut deps : Array Import := #[]
  for s in imports do
    let n:=s.toName
    unless allowedImport n do throw (IO.userError s!"unapproved import {s}")
    deps:=deps.push {module:=n}
  initSearchPath (← findSysroot)
  let env ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  let mut seen : NameSet := {}
  let mut mismatch := 0
  for row in rows do
    let [ns,orig] := row.splitOn "\t" | throw (IO.userError "bad owner map")
    let n:=ns.toName
    if seen.contains n then throw (IO.userError "duplicate exact name")
    let some actual := env.find? n | throw (IO.userError s!"actual imported absent {n}")
    let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"owner absent {n}")
    let owner:=env.header.moduleNames[idx.toNat]!
    let ownerPath ← findOLean owner
    let (om,r1) ← readModuleData ownerPath
    let (raw,r2) ← readModuleData ⟨orig⟩
    let _keep:=r1
    let _keep2:=r2
    let some source:=raw.constants.find? (fun x=>x.name==n) | throw (IO.userError s!"original raw absent {n}")
    let some ownerRaw:=om.constants.find? (fun x=>x.name==n) | throw (IO.userError s!"actual owner raw absent {n}")
    let t1:=mismatchTag source ownerRaw
    let t2:=mismatchTag source actual
    if t1 != "EXACT_LITERAL" || t2 != "EXACT_LITERAL" then mismatch:=mismatch+1
    IO.println s!"OWNER_COMPARE\t{n}\t{t1}\t{t2}\t{owner}\t{ownerPath}\t{orig}"
    seen:=seen.insert n
  IO.println s!"OWNER_COMPARE_TOTAL\t{seen.size}\tmismatches={mismatch}"
  unless seen.size==2 && mismatch==0 do throw (IO.userError "owner literal mismatch")
  let mut missingExt : List String := []
  let mut already : List String := []
  let mut missingBase : List String := []
  for n in ext do unless env.contains n.toName do missingExt:=n::missingExt
  for n in selected do if env.contains n.toName then already:=n::already
  for n in terminals do unless env.contains n.toName do missingBase:=n::missingBase
  IO.println s!"EXTERNAL_ACTUAL\ttotal={ext.length}\tpresent={ext.length-missingExt.length}\tmissing={missingExt.length}"
  IO.println s!"NEW_ACTUAL_ABSENT\ttotal={new.size}\tabsent={new.size-already.length}\talready={already.length}"
  IO.println s!"BASE_ACTUAL\ttotal={terminals.length}\tpresent={terminals.length-missingBase.length}\tmissing={missingBase.length}"
  for n in missingExt.reverse do IO.println s!"EXTERNAL_MISSING\t{n}"
  for n in already.reverse do IO.println s!"NEW_ALREADY_PRESENT\t{n}"
  for n in missingBase.reverse do IO.println s!"BASE_MISSING\t{n}"
  unless missingExt.isEmpty && already.isEmpty && missingBase.isEmpty do throw (IO.userError "updated compatibility preflight mismatch")
  IO.println s!"ACTUAL_IMPORTED_PREFLIGHT_PASS normalized_unique={normalized.size}; NO_REPLAY"
