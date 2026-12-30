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
      | .unknownConstant _ n => s!"unknown {n}"
      | .alreadyDeclared _ n => s!"duplicate {n}"
      | .other s => s
      | .deterministicTimeout => "timeout"
      | .deepRecursion => "recursion"
      | .exprTypeMismatch _ _ _ _ => "type mismatch"
      | .declTypeMismatch _ _ _ => "declaration type mismatch"
      | _ => "rejected"
    throw <| IO.userError s!"kernel: {d.getNames} {reason}"

partial def insertAll (db : DB) (env : Environment) (n : Name) (busy : NameSet := {}) : IO Environment := do
  if env.contains n then return env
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
      return h
    | .recInfo q =>
      let some hd := q.all.head? | throw <| IO.userError "no recursor parent"
      let h ← insertAll db env hd next
      unless h.contains n do throw <| IO.userError s!"missing recursor {n}"
      return h
    | _ => throw <| IO.userError s!"cannot add {n}"
  for x in extra do
    if !ignoreNames.contains x && x != n then
      e ← insertAll db e x next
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
    {fileName:="JoinV1306.lean",fileMap:=default,maxHeartbeats:=0,maxRecDepth:=400000}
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

def main : IO Unit := do
  initSearchPath (←findSysroot)


  let deps : Array Import := #[{module:=`JoinedV1270}]
  let e ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  IO.println s!"baseline modules {e.header.moduleNames.size}"
  (← IO.getStdout).flush
  let present : NameSet := e.header.moduleNames.foldl (fun t m=>t.insert m) {}
  let orig ← searchPathRef.get
  let some src ← IO.getEnv "Y_MAIN" | throw <| IO.userError "missing path"
  searchPathRef.set (System.SearchPath.parse src ++ orig)
  let mut stack:List Name:=[`BoxAA1306,`SmallAA1293]
  let mut done:NameSet:={}
  let mut db:DB:={}
  repeat
    let n::ns:=stack | break
    stack:=ns
    if done.contains n || present.contains n then continue
    done:=done.insert n
    if n.getRoot != n || [`Lean,`Init,`Std,`Batteries,`Mathlib,`Aesop,`Qq,`Plausible].contains n then
      continue
    let f ← findOLean n
    let (m,_) ← readModuleData f
    for ci in m.constants do
      let q:=if n.toString.startsWith "ProofM" || n.toString.startsWith "ProofW" ||
          n.toString.startsWith "ProofBB" then qualify n ci else ci
      db:=db.insert q.name q
    for i in m.imports do stack:=i.module::stack
  searchPathRef.set orig
  IO.println s!"sources {deps.size} candidates {db.size}"
  (← IO.getStdout).flush
  let mut env:=e.setMainModule `JoinedV1306
  let localProofs:=[`RectangularH3.SmallW.Raw.whole1293,`RectangularH3.Reduction980.validHigherAA]
  for n in [`RectangularH3.Reduction980.second1306,`RectangularH3.Reduction980.two1306,
      `RectangularH3.Reduction980.both1306]++localProofs do
    IO.println s!"checking {n}"
    (← IO.getStdout).flush
    env ← insertAll db env n
  let cells:=mkConst `RectangularH3.SmallW.Raw.whole1293
  let D:=mkConst `RectangularH3.U2Sector40.bounds1086
  let T:=mkConst `RectangularH3.U2Sector40.region1086
  let C:=mkConst `RectangularH3.U2Sector40.further1094
  let rawTail:=mkApp3 (mkConst `RectangularH3.Reduction980.tail1098) D T C
  let scope:=mkApp (mkConst `RectangularH3.U2Sector40.trim1112) rawTail
  let u2:=mkConst `RectangularH3.Reduction980.originalSecond

  let port:=mkConst `RectangularH3.Reduction980.secondPort1113
  let rest:=mkApp port (mkApp (mkConst `RectangularH3.Reduction980.after1293) scope)
  let F:=mkConst `RectangularH3.Reduction980.finite1275
  let F2:=mkConst `RectangularH3.Reduction980.finite1293
  let rhs:=mkApp2 (mkConst `And) rest F2
  let second:=`RectangularH3.Unified269.second1306
  let goal:=`RectangularH3.Unified269.exact1306
  let target:=`RectangularH3.Unified269.official1306
  let finiteEq:=`RectangularH3.Unified269.finiteEq1306
  let lhs:=mkConst `RectangularH3.Upper.Ridge.Verified950.H3
  let base:=mkConst `RectangularH3.H3Exact
  let applyCut:=mkApp (mkConst `RectangularH3.Reduction980.both1306) cells
  env ← certify env second (mkApp2 (mkConst `Iff) u2 rest)
    (mkApp4 (mkConst `RectangularH3.Reduction980.second1306) cells u2 scope (mkConst `RectangularH3.Unified269.second1270))
  env ← certify env finiteEq (mkApp2 (mkConst `Iff) F F2)
    (mkApp (mkConst `RectangularH3.Reduction980.two1306) cells)
  env ← certify env goal (mkApp2 (mkConst `Iff) base rhs)
    (mkApp3 applyCut base scope (mkConst `RectangularH3.Unified269.exact1275))
  env ← certify env target (mkApp2 (mkConst `Iff) lhs rhs)
    (mkApp3 applyCut lhs scope (mkConst `RectangularH3.Unified269.official1275))
  let proofs:=[finiteEq,target,goal,second]++localProofs
  let mut statement:=mkConst `True
  let mut evidence:=mkConst `True.intro
  for n in proofs.reverse do
    let some ci:=env.find? n | throw (IO.userError s!"missing target {n}")
    evidence:=mkApp4 (mkConst `And.intro) ci.type statement (mkConst n) evidence
    statement:=mkApp2 (mkConst `And) ci.type statement
  let allProofs:=`RectangularH3.Unified269.bundle1306
  env ← certify env allProofs statement evidence
  writeModule env "JoinedV1306.olean" false
  IO.println "Module saved. Checking transitive axioms of the conjunction."
  (← IO.getStdout).flush
  axiomsOf env allProofs
  IO.println "Kernel checked the new U2/FA/FB reduction."
