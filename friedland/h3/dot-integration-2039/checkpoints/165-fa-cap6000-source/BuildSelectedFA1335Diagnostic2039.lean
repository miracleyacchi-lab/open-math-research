import Lean.Environment
import Lean.Util.CollectAxioms
import Lean.CoreM
open Lean

abbrev DB := Std.HashMap Name ConstantInfo
def getC (db : DB) (n : Name) : IO ConstantInfo := do
  let some ci := db[n]? | throw <| IO.userError s!"missing declaration {n}"
  if ci.isUnsafe then throw <| IO.userError s!"unsafe declaration {n}"
  return ci

def checkedAdd (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 1500000000 500000 d none (doCheck:=true) with
  | .ok e => return e
  | .error k =>
    let reason := match k with
      | .unknownConstant _ n => s!"unknownConstant {n}"
      | .alreadyDeclared _ n => s!"alreadyDeclared {n}"
      | .declTypeMismatch _ _ _ => "declTypeMismatch"
      | .declHasMVars _ n _ => s!"declHasMVars {n}"
      | .declHasFVars _ n _ => s!"declHasFVars {n}"
      | .funExpected _ _ _ => "funExpected"
      | .typeExpected _ _ _ => "typeExpected"
      | .letTypeMismatch _ _ n _ _ => s!"letTypeMismatch {n}"
      | .exprTypeMismatch _ _ _ _ => "exprTypeMismatch"
      | .appTypeMismatch _ _ _ _ _ => "appTypeMismatch"
      | .invalidProj _ _ _ => "invalidProj"
      | .thmTypeIsNotProp _ n _ => s!"thmTypeIsNotProp {n}"
      | .other msg => s!"other: {msg}"
      | .deterministicTimeout => "deterministicTimeout"
      | .excessiveMemory => "excessiveMemory"
      | .deepRecursion => "deepRecursion"
      | .interrupted => "interrupted"
    throw <| IO.userError s!"kernel exception ctorIdx={k.ctorIdx}: {d.getNames} {reason}"

/-- Exact type/level check for every selected raw declaration available in DB.
For newly inserted def/theorem/opaque declarations, verify the literal copied value. -/
def verifyStored (db : DB) (env : Environment) (n : Name) (newly : Bool := false) : IO Unit := do
  let some raw := db[n]? | return
  let some actual := env.find? n | throw (IO.userError s!"missing selected declaration after replay {n}")
  unless actual.levelParams == raw.levelParams do throw (IO.userError s!"level params mismatch {n}")
  unless actual.type == raw.type do
    match actual,raw with
    | .recInfo _,.recInfo _ =>
      let .ok true := Kernel.isDefEq env {} actual.type raw.type |
        throw (IO.userError s!"generated recursor exact type mismatch {n}")
      IO.println s!"generated recursor TYPE DEFEQ {n}"
    | _,_ => throw (IO.userError s!"selected literal type mismatch {n}")
  match actual,raw with
  | .defnInfo a,.defnInfo b => unless a.value == b.value do throw (IO.userError s!"definition value mismatch {n}")
  | .thmInfo a,.thmInfo b => if newly then unless a.value == b.value do throw (IO.userError s!"proof value mismatch {n}")
  | .opaqueInfo a,.opaqueInfo b => unless a.value == b.value do throw (IO.userError s!"opaque value mismatch {n}")
  | .inductInfo a,.inductInfo b => unless a.all == b.all && a.ctors == b.ctors do throw (IO.userError s!"mutual family mismatch {n}")
  | .ctorInfo a,.ctorInfo b => unless a.induct == b.induct do throw (IO.userError s!"constructor family mismatch {n}")
  | .recInfo a,.recInfo b => unless a.all == b.all do throw (IO.userError s!"recursor family mismatch {n}")
  | .axiomInfo _,.axiomInfo _ => pure () -- only preexisting approved standard axioms
  | _,_ => throw (IO.userError s!"raw declaration kind mismatch {n}")

partial def insertAll (db : DB) (env : Environment) (n : Name) (busy : NameSet := {}) : IO Environment := do
  if env.contains n then
    verifyStored db env n
    return env
  if busy.contains n then throw <| IO.userError s!"cycle {n}"
  let v ← getC db n
  let mut e := env
  let mut extra := v.getUsedConstantsAsSet
  for x in extra do
    if [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler, `Lean.ofReduceNat].contains x then
      throw (IO.userError s!"unexpected dependency {x} in {n}")
  let mut ignoreNames : NameSet := {} 
  let next := busy.insert n
  let d ← match v with
    | .thmInfo v => pure <| Declaration.thmDecl v
    | .defnInfo v => pure <| Declaration.defnDecl v
    | .opaqueInfo v => pure <| Declaration.opaqueDecl v
    | .inductInfo v =>
      extra := {}
      let mut its : List InductiveType := []
      for j in v.all do
        let .inductInfo t ← getC db j | throw <| IO.userError "expected inductive"
        ignoreNames := ignoreNames.insert j
        for x in t.type.getUsedConstants do extra := extra.insert x
        let mut ct : List Constructor := []
        for k in t.ctors do
          let .ctorInfo f ← getC db k | throw <| IO.userError "expected constructor"
          for x in f.type.getUsedConstants do extra := extra.insert x
          ct := {name:=k, type:=f.type}::ct
        its := {name:=j,type:=t.type,ctors:=ct.reverse}::its
      pure <| Declaration.inductDecl v.levelParams v.numParams its.reverse false
    | .ctorInfo q =>
      let h ← insertAll db env q.induct next
      unless h.contains n do throw <| IO.userError s!"missing constructor {n}"
      verifyStored db h n
      return h
    | .recInfo q =>
      let some hd := q.all.head? | throw <| IO.userError "no recursor parent"
      let h ← insertAll db env hd next
      unless h.contains n do throw <| IO.userError s!"missing recursor {n}"
      verifyStored db h n
      return h
    | _ => throw <| IO.userError s!"cannot add {n}"
  for x in extra do
    if !ignoreNames.contains x && x != n then
      e ← insertAll db e x next
  if e.contains n then
    verifyStored db e n
    return e
  let h ← checkedAdd e d
  verifyStored db h n true
  if let .inductInfo v := v then
    for j in v.all do
      verifyStored db h j
      let .inductInfo t ← getC db j | throw (IO.userError s!"expected raw inductive {j}")
      for k in t.ctors do verifyStored db h k
  IO.println s!"verified {n}"
  return h

def axiomsOf (e : Environment) (decl : Name) : IO Unit := do
  let (ax,_) ← (collectAxioms decl : CoreM (Array Name)).toIO
    {fileName:="BuildSelectedActualCore2039.lean",fileMap:=default,maxHeartbeats:=0,maxRecDepth:=400000}
    {env:=e}
  IO.println s!"AXIOMS {decl} {ax}"
  for n in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throw (IO.userError s!"unapproved axiom {n}")

def sameRawValue (l r : ConstantInfo) : Bool :=
  l.type == r.type && l.levelParams == r.levelParams &&
  (match l,r with
  | .thmInfo _,.thmInfo _ => true -- exact type; chosen raw theorem independently checked
  | .defnInfo a,.defnInfo b => a.value == b.value
  | .opaqueInfo a,.opaqueInfo b => a.value == b.value
  | .ctorInfo a,.ctorInfo b => a.induct == b.induct
  | .inductInfo a,.inductInfo b => a.all == b.all && a.ctors == b.ctors
  | .recInfo a,.recInfo b => a.all == b.all
  | .axiomInfo _,.axiomInfo _ => true
  | _,_ => false)
/-! Source-only fallback generator. This copies no module or predicate by
re-elaboration; it reads exact serialized old declarations and kernel-checks
only their complete type/value dependency closure. Actual run requires parent
resource authorization, exact pinned provider manifests, and independent K. -/

def lines (p : String) : IO (List String) := do
  return ((←IO.FS.readFile p).splitOn "\n").filter (· != "")
def standardModule (n : Name) : Bool :=
  [`Mathlib,`Lean,`Init,`Std,`Batteries,`Aesop,`Qq,`Plausible,`Cli,`ProofWidgets,`ImportGraph,`LeanSearchClient].any (fun x => x.isPrefixOf n)

structure Preflight where
  seen : NameSet := {}
  chosen : NameSet := {}
  imported : NameSet := {}
  missing : NameSet := {}

partial def preflight (db : DB) (base : Environment) (n : Name) (st : Preflight) : IO Preflight := do
  if st.seen.contains n then return st
  let mut s := {st with seen:=st.seen.insert n}
  if [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler].contains n then
    throw (IO.userError s!"BANNED preflight dependency {n}")
  if base.contains n then
    verifyStored db base n
    return {s with imported:=s.imported.insert n}
  let some ci := db[n]? | return {s with missing:=s.missing.insert n}
  if ci.isUnsafe then throw (IO.userError s!"unsafe preflight declaration {n}")
  s := {s with chosen:=s.chosen.insert n}
  let mut deps := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo v =>
    for j in v.all do
      deps := deps.insert j
      if let some (.inductInfo t) := db[j]? then
        for k in t.ctors do deps := deps.insert k
  | .ctorInfo v => deps := deps.insert v.induct
  | .recInfo v => for j in v.all do deps := deps.insert j
  | _ => pure ()
  for x in deps do
    if x != n then s ← preflight db base x s
  return s

def main (args : List String) : IO Unit := do
  let [moduleFile,rootsFile,providersFile,importsFile,externalNamesFile,expectedNamesFile,generatedExtrasFile] := args |
    throw (IO.userError "usage: BuildSelectedDP29Stage2039 <stage module> <literal roots> <exact providers> <prior selected imports> <all external names> <expected new exact names> <generated extras>")
  let moduleN := moduleFile.toName
  unless moduleN.toString.startsWith "SelectedActual" do throw (IO.userError "unexpected output module name")
  let roots ← lines rootsFile
  let paths ← lines providersFile
  let imports ← lines importsFile
  if roots.isEmpty || paths.isEmpty || imports.isEmpty then throw (IO.userError "empty selected input")
  let mut deps : Array Import := #[]
  for s in imports do
    let n := s.toName
    unless standardModule n || n.toString.startsWith "SelectedActual" do
      throw (IO.userError s!"unapproved project import in selected core {n}")
    deps := deps.push {module:=n}
  initSearchPath (← findSysroot)
  let base ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  IO.println s!"STANDARD/APPROVED SELECTED IMPORTS {deps.size}"
  (←IO.getStdout).flush
  let ext ← lines externalNamesFile
  let mut absent : List String := []
  for n in ext do
    unless base.contains n.toName do absent := n::absent
  IO.println s!"EXTERNAL NAME PREFLIGHT total={ext.length} present={ext.length-absent.length} missing={absent.length}"
  for n in absent.reverse do IO.println s!"EXTERNAL NAME MISSING {n}"
  (←IO.getStdout).flush
  unless absent.isEmpty do throw (IO.userError "external-name preflight incomplete; no declaration replay started")
  let mut db : DB := {}
  let mut owners : Std.HashMap Name String := {}
  let mut alternativeProofs : Std.HashMap Name (List String) := {}
  let mut regions := []
  for p in paths do
    let (m,r) ← readModuleData ⟨p⟩
    regions := r::regions
    for ci in m.constants do
      if let some old := db[ci.name]? then
        unless sameRawValue ci old do throw (IO.userError s!"conflicting raw provider {ci.name} in {p} versus {owners[ci.name]?}")
        if let (.thmInfo a,.thmInfo b) := (ci,old) then
          if a.value != b.value then
            let prior := (alternativeProofs[ci.name]?).getD []
            alternativeProofs := alternativeProofs.insert ci.name (p::prior)
      else
        db := db.insert ci.name ci
        owners := owners.insert ci.name p
  let _keep := regions
  IO.println s!"RAW CANDIDATES {db.size}, roots {roots.length}"
  let mut chosen : Preflight := {}
  for r in roots do chosen ← preflight db base r.toName chosen
  IO.println s!"PREFLIGHT selected={chosen.chosen.size} actual_imported={chosen.imported.size} missing={chosen.missing.size}"
  for n in chosen.missing do IO.println s!"PREFLIGHT MISSING {n}"
  (← IO.getStdout).flush
  unless chosen.missing.isEmpty do throw (IO.userError "exact dependency preflight incomplete; no declaration replay started")
  let expected := (← lines expectedNamesFile).map String.toName
  let extras := (← lines generatedExtrasFile).map String.toName
  let mut expectedSet : NameSet := {}
  for n in expected do expectedSet:=expectedSet.insert n
  unless expectedSet.size==expected.length && chosen.chosen.size==expectedSet.size do
    throw (IO.userError s!"stage selected count mismatch chosen={chosen.chosen.size} expected={expectedSet.size}")
  for n in expectedSet do
    unless chosen.chosen.contains n do throw (IO.userError s!"stage preflight expected exact name absent {n}")
  let mut normalized : Std.HashMap Name Name := {}
  for n in expected++extras do
    let k := privateToUserName n
    if let some old := normalized[k]? then throw (IO.userError s!"stage normalized duplicate {n} vs {old}")
    normalized:=normalized.insert k n
  for n in extras do
    if base.contains n || chosen.chosen.contains n then throw (IO.userError s!"unexpected generated extra already present/chosen {n}")
    let _ ← getC db n
  IO.println s!"STAGE EXACT PREFLIGHT expected={expected.length} generated_extras={extras.length} normalized_unique={normalized.size}"
  (← IO.getStdout).flush
  for n in chosen.chosen do
    IO.println s!"CHOSEN RAW {n} : provider {owners[n]?}"
    if let some alternatives := alternativeProofs[n]? then
      let ci ← getC db n
      IO.println s!"DUPLICATE EXACT THEOREM TYPE {n} : {ci.type}; chosen {owners[n]?}; alternative raw proof providers {alternatives}; chosen proof will be checkedAdd checked"
  for n in chosen.imported do
    if let some ci := db[n]? then
      IO.println s!"EXISTING EXACT RAW TYPE {n} : {ci.type}; retained from actual imported env; all requested roots transitively axiom audited"
  (←IO.getStdout).flush
  let mut env := base.setMainModule moduleN
  for r in roots do
    let n := r.toName
    IO.println s!"ROOT {n}"
    (← IO.getStdout).flush
    env ← insertAll db env n
    verifyStored db env n
  for n in expected++extras do verifyStored db env n true
  IO.println s!"STAGE EXACT POSTCHECK expected={expected.length} generated_extras={extras.length}"
  (← IO.getStdout).flush
  for r in roots do axiomsOf env r.toName
  writeModule env ⟨moduleN.toString++".olean"⟩ false
  IO.println s!"MODULE SAVED {moduleN}; independent K required, no new mathematical closure."
