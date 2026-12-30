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
  match env.addDeclCore 0 500000 d none (doCheck:=true) with
  | .ok e => return e
  | .error k =>
    let reason := match k with
      | .unknownConstant _ n => s!"unknown {n}"
      | .alreadyDeclared _ n => s!"duplicate {n}"
      | .other s => s
      | .deterministicTimeout => "timeout"
      | .deepRecursion => "recursion"
      | .exprTypeMismatch _ _ _ _ => "type mismatch"
      | .declTypeMismatch _ _ _ => "declaration type mismatch"
      | _ => "rejected"
    throw <| IO.userError s!"kernel: {d.getNames} {reason}"


def sameInfo (x y : ConstantInfo) : Bool :=
  x.type == y.type && x.levelParams == y.levelParams &&
  (match x.value?, y.value? with
   | some u, some v => u == v
   | none, none => true
   | _, _ => false)

partial def insertAll (mismatchRef : IO.Ref (Array Name)) (seenRef : IO.Ref NameSet) (db : DB) (env : Environment) (n : Name) (busy : NameSet := {}) : IO Environment := do
  if env.contains n then
    if !(← seenRef.get).contains n then
      seenRef.modify (·.insert n)
      if let some old := env.find? n then
        if let some new := db[n]? then
          unless sameInfo old new do mismatchRef.modify (·.push n)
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
      let h ← insertAll mismatchRef seenRef db env q.induct next
      unless h.contains n do throw <| IO.userError s!"missing constructor {n}"
      return h
    | .recInfo q =>
      let some hd := q.all.head? | throw <| IO.userError "no recursor parent"
      let h ← insertAll mismatchRef seenRef db env hd next
      unless h.contains n do throw <| IO.userError s!"missing recursor {n}"
      return h
    | _ => throw <| IO.userError s!"cannot add {n}"
  for x in extra do
    if !ignoreNames.contains x && x != n then
      e ← insertAll mismatchRef seenRef db e x next
  if e.contains n then return e
  let h ← checkedAdd e d
  IO.println s!"verified {n}"
  return h

def certify (e : Environment) (decl : Name) (goal proof : Expr) : IO Environment := do
  let .ok ty := Kernel.check e {} proof | throw (IO.userError s!"bad proof {decl}")
  let .ok true := Kernel.isDefEq e {} ty goal | throw (IO.userError s!"wrong target {decl}")
  let out ← checkedAdd e (.thmDecl {name:=decl,levelParams:=[],type:=goal,value:=proof})
  IO.println s!"KERNEL OK {decl} : {goal}"
  (← IO.getStdout).flush
  return out

def axiomsOf (e : Environment) (decl : Name) : IO Unit := do
  let (ax,_) ← (collectAxioms decl : CoreM (Array Name)).toIO
    {fileName:="ClaudeJoinA.lean",fileMap:=default,maxHeartbeats:=0,maxRecDepth:=400000}
    {env:=e}
  IO.println s!"AXIOMS {decl} {ax}"
  for n in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throw (IO.userError s!"unapproved axiom {n}")

/-- Private constants from different numerical modules have different full
names but can have the same normalized name. Qualify the private helpers
by their module when replaying their proof terms in one environment. -/
def scopedKey (m n:Name) : Name :=
  if isPrivateName n && ((Name.append `_private m).isPrefixOf n) then
    Name.append (Name.append `RectangularH3.LocalProof1306 m) (privateToUserName n)
  else n

def qualifyExpr (m:Name) (e:Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => if isPrivateName n then some (.const (scopedKey m n) us) else none
    | _ => none

def qualify (m:Name) (ci:ConstantInfo) : ConstantInfo :=
  let f:=scopedKey m
  let g:=qualifyExpr m
  match ci with
  | .defnInfo v => .defnInfo {v with name:=f v.name, type:=g v.type, value:=g v.value, all:=v.all.map f}
  | .thmInfo v => .thmInfo {v with name:=f v.name, type:=g v.type, value:=g v.value, all:=v.all.map f}
  | .opaqueInfo v => .opaqueInfo {v with name:=f v.name, type:=g v.type, value:=g v.value, all:=v.all.map f}
  | other => other

def main (_args : List String) : IO Unit := do
  initSearchPath (←findSysroot)
  let orig ← searchPathRef.get
  let some src ← IO.getEnv "Y_MAIN" | throw <| IO.userError "missing path"
  searchPathRef.set (System.SearchPath.parse src)
  let mut stack:List Name:=[`MultiRoot1112,`Large1086,`Front1094,`SmallAA1293,`PayAA1314,`ClaudeTops7]
  let mut done:NameSet:={}
  let mut db:DB:={}
  let mut mods:=0
  let mut extDeps:NameSet:={}
  repeat
    let n::ns:=stack | break
    stack:=ns
    if done.contains n then continue
    done:=done.insert n
    if [`Lean,`Init,`Std,`Batteries,`Mathlib,`Aesop,`Qq,`Plausible,`ProofWidgets,`LeanSearchClient,`ImportGraph].contains n.getRoot then
      extDeps:=extDeps.insert n
      continue
    let f ← findOLean n
    let (m,_) ← readModuleData f
    mods:=mods+1
    for ci in m.constants do
      let q:=if n.toString.startsWith "ProofM" || n.toString.startsWith "ProofW" ||
          n.toString.startsWith "ProofBB" then qualify n ci else ci
      db:=db.insert q.name q
    for i in m.imports do stack:=i.module::stack
  searchPathRef.set orig
  IO.println s!"modules read {mods} candidates {db.size} external deps {extDeps.size}"
  (← IO.getStdout).flush
  let mut deps : Array Import := #[{module:=`BoxAA1315}]
  for x in extDeps.toList do
    if x.getRoot != `Init && x.getRoot != `Lean && x.getRoot != `Std then
      deps:=deps.push {module:=x}
  let e ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  IO.println s!"baseline modules {e.header.moduleNames.size}"
  (← IO.getStdout).flush
  let mut env:=e.setMainModule `JoinedClaudeA
  let mismatchRef ← IO.mkRef (#[]:Array Name)
  let seenRef ← IO.mkRef ({}:NameSet)
  let targets:=[`RectangularH3.U2Sector40.trim1112,`RectangularH3.U2Sector40.bounds1086,
    `RectangularH3.U2Sector40.region1086,`RectangularH3.U2Sector40.further1094,
    `RectangularH3.SmallW.Raw.whole1293,`RectangularH3.SmallW.Raw.whole1314,
    `RectangularH3.SmallW.Raw.ClaudeP3.Tops8Goal,`RectangularH3.SmallW.Raw.ClaudeP3.tops8_r,
    `RectangularH3.SmallW.Raw.ClaudeP3.closeTop,`RectangularH3.SmallW.Raw.ClaudeP3.reduceTop,
    `RectangularH3.SmallW.Raw.ClaudeP3.g02,`RectangularH3.SmallW.Raw.ClaudeP3.g03,
    `RectangularH3.SmallW.Raw.ClaudeP3.g04,`RectangularH3.SmallW.Raw.ClaudeP3.g05,
    `RectangularH3.SmallW.Raw.ClaudeP3.g06,`RectangularH3.SmallW.Raw.ClaudeP3.g07,
    `RectangularH3.SmallW.Raw.ClaudeP3.g08]
  for n in targets do
    IO.println s!"checking {n}"
    (← IO.getStdout).flush
    env ← insertAll mismatchRef seenRef db env n
  let mm ← mismatchRef.get
  IO.println s!"MISMATCH {mm.size}"
  for n in mm do IO.println s!"MISMATCH {n}"
  for n in targets do
    let some ci:=env.find? n | throw (IO.userError s!"missing {n}")
    if let .thmInfo _ := ci then axiomsOf env n
  writeModule env "JoinedClaudeA.olean" false
  IO.println "Module saved."
