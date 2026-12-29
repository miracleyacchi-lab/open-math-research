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
    {fileName:="Join992.lean",fileMap:=default,maxHeartbeats:=0,maxRecDepth:=400000}
    {env:=e}
  IO.println s!"AXIOMS {decl} {ax}"
  for n in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throw (IO.userError s!"unapproved axiom {n}")

def main (args:List String) : IO Unit := do
  let [safe,manifest] := args | throw (IO.userError "expected independent modules and transfer manifest")
  initSearchPath (←findSysroot)
  let mut deps : Array Import := #[{module:=`Root269}]
  for name in (←IO.FS.lines safe) do deps := deps.push {module:=name.toName}
  let mut db:DB:={}
  for name in (←IO.FS.lines manifest) do
    let f ← findOLean name.toName
    let (m,_) ← readModuleData f
    for ci in m.constants do db:=db.insert ci.name ci
  IO.println s!"sources {deps.size} candidates {db.size}"
  (← IO.getStdout).flush
  let e ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  IO.println s!"baseline modules {e.header.moduleNames.size}"
  (← IO.getStdout).flush
  unless e.contains `RectangularH3.Unified269.exactRoot do throw (IO.userError "old proof missing")
  unless !e.contains `RectangularH3.Unified269.fullFC do throw (IO.userError "FC already present")
  unless !e.contains `RectangularH3.Upper.Ridge.fourth949 do throw (IO.userError "fourth already present")
  let mut env := e.setMainModule `Joined992
  let name:=`RectangularH3.Unified269.upstream979
  env ← insertAll db env name
  let rhs := mkConst `RectangularH3.Unified269.three979
  let lhs := mkConst `RectangularH3.Upper.Ridge.Verified950.H3
  let base := mkConst `RectangularH3.H3Exact
  let root := mkConst `RectangularH3.Unified269.exactRoot
  let full:=`RectangularH3.Unified269.official983
  let nativeGoal:=`RectangularH3.Unified269.noPremise983
  env ← certify env full (mkApp2 (mkConst `Iff) lhs rhs) (mkApp (mkConst name) root)
  env ← certify env nativeGoal (mkApp2 (mkConst `Iff) base rhs) (mkConst full)
  let name990 := `RectangularH3.Reduction980.exact990
  env ← insertAll db env name990
  let rhs990 := mkConst `RectangularH3.Reduction980.lastThree
  let target990 := `RectangularH3.Unified269.official992
  let goal990 := `RectangularH3.Unified269.exact992
  env ← certify env goal990 (mkApp2 (mkConst `Iff) base rhs990) (mkApp (mkConst name990) root)
  env ← certify env target990 (mkApp2 (mkConst `Iff) lhs rhs990) (mkConst goal990)
  writeModule env "Joined992.olean" false
  axiomsOf env full
  axiomsOf env target990
  IO.println "Kernel checked old root, U4, FC and three-input equivalence."
