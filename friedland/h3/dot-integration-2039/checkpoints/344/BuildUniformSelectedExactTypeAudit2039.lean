import Lean.Environment
import Lean.Util.CollectAxioms
import Lean.CoreM
open Lean

/-! SOURCE ONLY generic exact type audit for a future already strict/K-checked
selected stage. Read actual new own names and original raw root declarations;
import ONLY exact selected stage and compare literal level/type/value. Each
original theorem root gets a checked alias with exact type and a single Const
proof (no re-elaboration or original proof reexecution). Other root kinds get
literal type/value/family checks and original recursor defeq if necessary.
Separate audit module must pass independent K. No new geometry/coverage. -/

def lines (p : String) : IO (List String) := do
  return ((←IO.FS.readFile p).splitOn "\n").filter (· != "")

def checkedAlias (env : Environment) (d : Declaration) : IO Environment := do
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
    throw (IO.userError s!"alias kernel exception ctorIdx={k.ctorIdx}: {reason}")

def auditAxioms (e : Environment) (n : Name) : IO Unit := do
  let (ax,_) ← (collectAxioms n : CoreM (Array Name)).toIO
    {fileName:="BuildUniformSelectedExactTypeAudit2039.lean",fileMap:=default,maxHeartbeats:=0,maxRecDepth:=400000}
    {env:=e}
  for a in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do
      throw (IO.userError s!"unapproved axiom {a}")
  IO.println s!"AXIOMS {n} {ax}"

def exactRootIdentity (env : Environment) (a b : ConstantInfo) : IO Unit := do
  unless a.levelParams == b.levelParams do throw (IO.userError s!"root levels differ {a.name}")
  unless a.type == b.type do
    match a,b with
    | .recInfo _,.recInfo _ =>
      let .ok true := Kernel.isDefEq env {} a.type b.type |
        throw (IO.userError s!"generated root recursor type mismatch {a.name}")
      IO.println s!"REC ROOT TYPE DEFEQ {a.name}"
    | _,_ => throw (IO.userError s!"literal root type mismatch {a.name}")
  let exactValue := match a,b with
    | .defnInfo x,.defnInfo y => x.value == y.value
    | .thmInfo x,.thmInfo y => x.value == y.value
    | .opaqueInfo x,.opaqueInfo y => x.value == y.value
    | .inductInfo x,.inductInfo y => x.all == y.all && x.ctors == y.ctors && x.numParams == y.numParams && x.numIndices == y.numIndices
    | .ctorInfo x,.ctorInfo y => x.induct == y.induct && x.numParams == y.numParams && x.numFields == y.numFields
    | .recInfo x,.recInfo y => x.all == y.all
    | _,_ => false
  unless exactValue do throw (IO.userError s!"literal root value/family mismatch {a.name}")
  IO.println s!"ROOT EXACT RAW LEVEL/TYPE/VALUE PASS {a.name}"

def main (args : List String) : IO Unit := do
  let [stageModule,auditModule,stageFile,rootsFile,rootMapFile,expectedFile,extrasFile] := args |
    throw (IO.userError "need selected stage/audit names, exact stage object, roots, original root map, expected and generated lists")
  let stageN := stageModule.toName
  let auditN := auditModule.toName
  unless stageN.toString.startsWith "SelectedActual" && auditN.toString.startsWith "SelectedActual" do
    throw (IO.userError "unexpected selected stage/type-audit names")
  let expected := ((←lines expectedFile)++(←lines extrasFile)).map String.toName
  let roots := (←lines rootsFile).map String.toName
  let mut expectedSet : NameSet := {}
  let mut normalized : NameSet := {}
  for n in expected do
    if expectedSet.contains n || normalized.contains (privateToUserName n) then
      throw (IO.userError s!"duplicate exact or normalized own name {n}")
    expectedSet:=expectedSet.insert n
    normalized:=normalized.insert (privateToUserName n)
  let (mod,region) ← readModuleData ⟨stageFile⟩
  let _keep := region
  let mut own : NameSet := {}
  for ci in mod.constants do
    if own.contains ci.name then throw (IO.userError s!"duplicate serialized own declaration {ci.name}")
    own:=own.insert ci.name
    unless expectedSet.contains ci.name do throw (IO.userError s!"unplanned serialized own declaration {ci.name}")
  unless own.size==expectedSet.size do throw (IO.userError s!"serialized own declaration set mismatch {own.size}/{expectedSet.size}")
  IO.println s!"EXACT SERIALIZED OWN NAME SET PASS {own.size}"
  let mut map : Std.HashMap Name String := {}
  let mut providers : Std.HashSet String := {}
  for l in (←lines rootMapFile) do
    let [n,p] := l.splitOn "\t" | throw (IO.userError "malformed root original-provider map")
    let name := n.toName
    if map.contains name then throw (IO.userError s!"duplicate root provider {name}")
    unless expectedSet.contains name && roots.contains name do throw (IO.userError s!"unplanned original root {name}")
    map:=map.insert name p
    providers:=providers.insert p
  unless map.size==roots.length && !roots.isEmpty do throw (IO.userError "root map count mismatch")
  let mut raw : Std.HashMap Name ConstantInfo := {}
  let mut regions := []
  for p in providers.toList do
    let (m,r) ← readModuleData ⟨p⟩
    regions:=r::regions
    for ci in m.constants do
      if map[ci.name]?==some p then
        if raw.contains ci.name then throw (IO.userError s!"duplicate original root constant {ci.name}")
        raw:=raw.insert ci.name ci
  let _keep2 := regions
  unless raw.size==roots.length do throw (IO.userError "original literal root set missing")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module:=stageN}] {} 0 (leakEnv:=true) (loadExts:=false)
  for n in expected do
    unless base.contains n do throw (IO.userError s!"actual imported selected name missing {n}")
  let mut e := base.setMainModule auditN
  let mut aliases := 0
  for n in roots do
    let some orig := raw[n]? | throw (IO.userError s!"missing raw root {n}")
    let some actual := base.find? n | throw (IO.userError s!"missing imported root {n}")
    exactRootIdentity base actual orig
    auditAxioms e n
    if let .thmInfo t := orig then
      let alias := Name.str auditN (s!"exactRoot{aliases}")
      if e.contains alias then throw (IO.userError s!"type audit alias already exists {alias}")
      let proof := Expr.const n (t.levelParams.map Level.param)
      let decl : Declaration := .thmDecl {name:=alias,levelParams:=t.levelParams,type:=t.type,value:=proof}
      e ← checkedAlias e decl
      let some (.thmInfo outAlias) := e.find? alias | throw (IO.userError "checked type alias missing")
      unless outAlias.levelParams == t.levelParams && outAlias.type == t.type && outAlias.value == proof do
        throw (IO.userError "type alias is not exact literal original type/proof constant")
      IO.println s!"CHECKED EXACT CONST ALIAS {alias} for {n}"
      auditAxioms e alias
      aliases:=aliases+1
  IO.println s!"EXACT TYPE AUDIT ROOTS {roots.length} aliases={aliases}"
  writeModule e ⟨auditN.toString++".olean"⟩ false
  IO.println s!"EXACT TYPE AUDIT MODULE SAVED {auditN}; independent K required"
