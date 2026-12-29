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
    {fileName:="Join1011.lean",fileMap:=default,maxHeartbeats:=0,maxRecDepth:=400000}
    {env:=e}
  IO.println s!"AXIOMS {decl} {ax}"
  for n in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throw (IO.userError s!"unapproved axiom {n}")

def main (args:List String) : IO Unit := do
  initSearchPath (←findSysroot)
  let deps : Array Import := #[{module:=`Joined992}, {module:=`Grid1001}, {module:=`Limits995}, {module:=`Cap1002}, {module:=`Edge1002}, {module:=`Both1009}, {module:=`Moves1008}]
  let mut db:DB:={}
  for name in [`Direct996,`Reduce1002,`Tight1010,`Port1010] do
    let f ← findOLean name
    let (m,_) ← readModuleData f
    for ci in m.constants do db:=db.insert ci.name ci
  IO.println s!"sources {deps.size} candidates {db.size}"
  (← IO.getStdout).flush
  let e ← importModules deps {} 0 (leakEnv:=true) (loadExts:=false)
  IO.println s!"baseline modules {e.header.moduleNames.size}"
  (← IO.getStdout).flush
  unless e.contains `RectangularH3.Unified269.exact992 do throw (IO.userError "previous proof missing")
  unless e.contains `RectangularH3.U2Sector40.movingGrid1001 do throw (IO.userError "new proof missing")
  let mut env:=e.setMainModule `Joined1011
  let pay:=`RectangularH3.Reduction980.Pay1001
  env ← insertAll db env pay
  let paid:=`RectangularH3.Reduction980.paid1011
  env ← certify env paid (mkConst pay) (mkConst `RectangularH3.U2Sector40.movingGrid1001)
  let parts:List (Name × Name × Name) :=
    [(`RectangularH3.Reduction980.close34, `RectangularH3.Reduction980.both34, `RectangularH3.Reduction980.twoExamples1011),
     (`RectangularH3.Reduction980.closeMoved, `RectangularH3.Reduction980.movedSector, `RectangularH3.Reduction980.moved1011),
     (`RectangularH3.Reduction980.close53, `RectangularH3.Reduction980.through53, `RectangularH3.Reduction980.u2Through53)]
  for (n,t,nm) in parts do
    env ← insertAll db env n
    env ← certify env nm (mkConst t) (mkApp (mkConst n) (mkConst paid))
  let px:=`RectangularH3.Reduction980.Pay1005
  let py:=`RectangularH3.Reduction980.Pay1008
  let x:=`RectangularH3.Reduction980.sender1011
  let y:=`RectangularH3.Reduction980.receiver1011
  env ← insertAll db env px
  env ← insertAll db env py
  env ← certify env x (mkConst px) (mkConst `RectangularH3.U2Sector40.movingGrid1005)
  env ← certify env y (mkConst py) (mkConst `RectangularH3.U2Sector40.privateGrid1008)
  let close:=`RectangularH3.Reduction980.close57
  env ← insertAll db env close
  let u2:=`RectangularH3.Reduction980.u2Through57
  env ← certify env u2 (mkConst `RectangularH3.Reduction980.through57)
    (mkApp3 (mkConst close) (mkConst paid) (mkConst x) (mkConst y))
  let specials:List (Name × Name × Name × Bool):=[
    (`RectangularH3.Reduction980.closeRoof, `RectangularH3.Reduction980.roofSector, `RectangularH3.Reduction980.roof1011, false),
    (`RectangularH3.Reduction980.closeMedium, `RectangularH3.Reduction980.mediumSector, `RectangularH3.Reduction980.medium1011, false),
    (`RectangularH3.Reduction980.project1010, `RectangularH3.Reduction980.secondEquivalence, `RectangularH3.Reduction980.second1011, true),
    (`RectangularH3.Reduction980.outside1010, `RectangularH3.Reduction980.secondOutside, `RectangularH3.Reduction980.outside1011, true)]
  for (n,t,nm,three) in specials do
    env ← insertAll db env n
    let f:=if three then mkApp (mkConst n) (mkConst paid) else mkConst n
    env ← certify env nm (mkConst t) (mkApp2 f (mkConst x) (mkConst y))
  let iffName:=`RectangularH3.Reduction980.finalStep
  env ← insertAll db env iffName
  let mid:=mkConst `RectangularH3.Reduction980.lastThree
  let rhs:=mkConst `RectangularH3.Reduction980.left1011
  let lhs:=mkConst `RectangularH3.Upper.Ridge.Verified950.H3
  let base:=mkConst `RectangularH3.H3Exact
  let red:=`RectangularH3.Reduction980.reduced1011
  env ← certify env red (mkApp2 (mkConst `Iff) mid rhs) (mkApp3 (mkConst iffName) (mkConst paid) (mkConst x) (mkConst y))
  let cut:=mkApp5 (mkConst `Iff.trans) base mid rhs (mkConst `RectangularH3.Unified269.exact992) (mkConst red)
  let goal:=`RectangularH3.Unified269.exact1011
  let target:=`RectangularH3.Unified269.official1011
  env ← certify env goal (mkApp2 (mkConst `Iff) base rhs) cut
  env ← certify env target (mkApp2 (mkConst `Iff) lhs rhs) (mkConst goal)
  let proofs := [target,u2,`RectangularH3.Reduction980.second1011,
    `RectangularH3.Reduction980.medium1011,`RectangularH3.Reduction980.roof1011,
    `RectangularH3.Reduction980.outside1011,`RectangularH3.Reduction980.twoExamples1011,
    `RectangularH3.Reduction980.moved1011,`RectangularH3.Reduction980.u2Through53,
    `RectangularH3.U2Sector40.case54_25817,`RectangularH3.U2Sector40.case54_25837,
    `RectangularH3.U2Sector40.case54_25841]
  let mut statement:=mkConst `True
  let mut evidence:=mkConst `True.intro
  for n in proofs.reverse do
    let some ci:=env.find? n | throw (IO.userError s!"missing target {n}")
    evidence:=mkApp4 (mkConst `And.intro) ci.type statement (mkConst n) evidence
    statement:=mkApp2 (mkConst `And) ci.type statement
  let allProofs:=`RectangularH3.Unified269.bundle1011
  env ← certify env allProofs statement evidence
  writeModule env "Joined1011.olean" false
  IO.println "Module saved. Checking transitive axioms of the conjunction."
  (← IO.getStdout).flush
  unless args.isEmpty do throw (IO.userError "no options expected")
  axiomsOf env allProofs
  IO.println "Kernel checked both constructions, five examples, d through 57 and the H3 equivalence."
