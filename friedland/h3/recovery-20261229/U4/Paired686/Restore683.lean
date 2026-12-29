import Lean.Environment
open Lean

def roots : Array Name := #[`RectangularH3.Bank29.apply31,`RectangularH3.Bank29.Fan49.grid,`RectangularH3.Bank29.Fan49.gridPartial,`RectangularH3.Bank29.Test,`RectangularH3.Bank29.apply89]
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

def baseMods : Array Name := #[`Physical681, `Final668, `Mathlib.Analysis.Calculus.ContDiff.Operations,
    `Mathlib.Analysis.Calculus.ContDiff.RCLike, `Mathlib.Analysis.Calculus.Deriv.Inv,
    `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv,
    `Mathlib.Analysis.Complex.Polynomial.Basic, `Mathlib.Algebra.CharZero.Infinite,
    `Mathlib.LinearAlgebra.Dimension.Constructions, `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas]

def main (args : List String) : IO Unit := do
  initSearchPath (←findSysroot)
  let mut db : DB := {}
  for line in (← IO.FS.lines (args.headD "inputpaths")) do
    let [_,file] := line.splitOn "\t" | throw (IO.userError "bad path")
    let (m,_) ← readModuleData file
    for v in m.constants do db := db.insert v.name v
  IO.println s!"Loaded {db.size} declarations for selection"
  (← IO.getStdout).flush
  let core : Array Import := #[{module:=`Physical681},{module:=`Final668}]
  let rest : Array Import := (baseMods.extract 2 baseMods.size).map fun n=>{module:=n}
  let e ← withImporting do
    let (_,st) ← (importModulesCore core .private).run default
    IO.println "Base passed"
    (← IO.getStdout).flush
    let (_,add) ← (importModulesCore rest .private).run st
    IO.println "Additional private math imports passed"
    (← IO.getStdout).flush
    finalizeImport add (core ++ rest) {} 0 true false .private (isModule:=false)
  IO.println s!"Base {e.header.moduleNames.size} modules"
  (← IO.getStdout).flush
  let extras : Array Name := #[`ContDiffAt.hasStrictFDerivAt,`ContDiff.mul,`HasDerivAt.mul_const,`HasDerivAt.fun_div,`HasDerivAt.congr_simp,`HasDerivAt.fun_sum,`PerfectSpace.not_isolated,`hasDerivAt_id',`CharZero.infinite,`HasFDerivAt.comp_hasDerivAt,`HasStrictFDerivAt.congr_of_eventuallyEq,`ContDiff.contDiffAt,`fderiv,`instPerfectSpace,`hasDerivAt_const_add_iff,`HasStrictFDerivAt.hasFDerivAt,`HasDerivAt.smul_const,`IsAlgClosed.instInfinite,`HasStrictFDerivAt,`HasDerivAt.const_mul,`ContDiff.add,`contDiffAt_pi,`contDiff_apply,`HasDerivAt.unique,`ContDiff,`hasFDerivAt_apply,`ContDiff.continuous,`contDiff_const,`Module.finrank_linearMap,`ContDiffAt,`HasFDerivAt.comp_hasDerivAt_of_eq,`HasDerivAt.congr_of_eventuallyEq,`ContDiffAt.div,`Module.Free.linearMap,`Module.Finite.linearMap,`HasDerivAt,`Complex.isAlgClosed,`HasDerivAt.const_sub,`HasFDerivAt,`HasStrictFDerivAt.map_nhds_eq_of_surj]
  for n in extras do
    unless e.contains n do IO.println s!"reference to check {n}"
  (← IO.getStdout).flush
  let mut env := e.setMainModule `Actual683
  for n in roots do
    env ← insertAll db env n
    IO.println s!"replayed root {n}"
    (← IO.getStdout).flush
  env ← insertAll db env `RectangularH3.Backwards107.YearEnd.RootPortFourth198
  IO.println "replayed original U4 definition"
  let k := `RectangularH3.Upper.Link.joined
  let goal := mkConst `RectangularH3.Upper.Link.outcome
  let proof := mkAppN (mkConst k) (roots.map fun n=>mkConst n)
  let nm := `RectangularH3.Upper.Link.allUpper
  let .ok ty := Kernel.check env {} proof | throw (IO.userError s!"kernel application failed {nm}")
  let .ok true := Kernel.isDefEq env {} ty goal | throw (IO.userError s!"wrong type for {nm}")
  env ← checkedAdd env (.thmDecl {name:=nm,levelParams:=[],type:=goal,value:=proof})
  IO.println s!"kernel verified {nm}"
  (← IO.getStdout).flush
  let tp := mkConst `Nat
  let scope := mkConst `RectangularH3.Backwards107.Scope
  let old := mkConst `RectangularH3.Backwards107.YearEnd.RootPortFourth198
  let P := mkBVar 0
  let a := mkBVar 2
  let b := mkBVar 1
  let c := mkBVar 0
  let expectation := mkApp3 (mkConst `RectangularH3.expected) a b c
  let hard := mkLambda `a .default tp <| mkLambda `b .default tp <| mkLambda `c .default tp <|
    mkApp4 (mkConst `RectangularH3.Backwards107.CurrentP71.hard) a b c expectation
  let pay := mkApp3 (mkConst `RectangularH3.Upper.Move.join)
    (mkConst `RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753)
    (mkConst `RectangularH3.Bank29.offer91) (mkConst `RectangularH3.Bank29.cycleGrid49)
  let .ok typ := Kernel.check env {} pay | throw (IO.userError "payment failed")
  let .ok true := Kernel.isDefEq env {} typ (mkConst `RectangularH3.Upper.Move.pays) | throw (IO.userError "payment type")
  let pn := `RectangularH3.Upper.Link.actualPayment635
  env ← checkedAdd env (.thmDecl {name:=pn,levelParams:=[],type:=typ,value:=pay})
  IO.println s!"kernel verified {pn}"
  IO.println s!"proof {pay}"
  let swap := mkApp3 (mkConst `RectangularH3.Upper.Move.prove654)
    (mkConst `RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753)
    (mkConst `RectangularH3.Bank29.offer91) (mkConst `RectangularH3.Bank29.cycleGrid49)
  let .ok tys := Kernel.check env {} swap | throw (IO.userError "swap payment failed")
  let .ok true := Kernel.isDefEq env {} tys (mkConst `RectangularH3.Upper.Move.usable654) | throw (IO.userError "swap payment type")
  let snm := `RectangularH3.Upper.Link.actualExchange657
  env ← checkedAdd env (.thmDecl {name:=snm,levelParams:=[],type:=tys,value:=swap})
  IO.println s!"kernel verified {snm}"
  IO.println s!"proof {swap}"
  let rows := mkApp (mkConst `RectangularH3.Upper.Move.grids656) swap
  let .ok tyr := Kernel.check env {} rows | throw (IO.userError "table failed")
  let .ok true := Kernel.isDefEq env {} tyr (mkConst `RectangularH3.Upper.Move.results656) | throw (IO.userError "table type")
  let rnm := `RectangularH3.Upper.Link.actualRows657
  env ← checkedAdd env (.thmDecl {name:=rnm,levelParams:=[],type:=tyr,value:=rows})
  IO.println s!"kernel verified {rnm}"
  IO.println s!"proof {rows}"
  let ordinary := mkLambda `P .default scope <| mkApp3 (mkConst `RectangularH3.Upper.Ridge.swap657) swap P hard
  let target := mkForall `P .default scope (mkApp2 (mkConst `Iff) (mkApp old P) (mkApp old (mkApp (mkConst `RectangularH3.Upper.Ridge.after657) P)))
  let .ok tyNew := Kernel.check env {} ordinary | throw (IO.userError "scope failed")
  let .ok true := Kernel.isDefEq env {} tyNew target | throw (IO.userError "scope type")
  let stn := `RectangularH3.Upper.Link.actualAny657
  env ← checkedAdd env (.thmDecl {name:=stn,levelParams:=[],type:=target,value:=ordinary})
  IO.println s!"kernel verified {stn}"
  IO.println s!"type {target}"
  IO.println s!"proof {ordinary}"
  let geom := mkConst `RectangularH3.Bank29.Fan49.gridPartial
  let goalS := mkForall `P .default scope (mkApp old (mkApp (mkConst `RectangularH3.Upper.Link.groupScope) P))
  let termS := mkLambda `P .default scope <| mkApp4 (mkConst `RectangularH3.Upper.Link.sharedAll) geom pay P hard
  let sn := `RectangularH3.Upper.Link.actualShared635
  env ← checkedAdd env (.thmDecl {name:=sn,levelParams:=[],type:=goalS,value:=termS})
  IO.println s!"kernel verified {sn}"
  IO.println s!"type {goalS}"
  IO.println s!"proof {termS}"
  let term6a := mkLambda `P .default scope <| mkApp5 (mkConst `RectangularH3.Upper.Link.throughSixAll) geom (mkConst nm) pay P hard
  let .ok ty6a := Kernel.check env {} term6a | throw (IO.userError "six failed")
  let sn6 := `RectangularH3.Upper.Link.actualThroughSix635
  env ← checkedAdd env (.thmDecl {name:=sn6,levelParams:=[],type:=ty6a,value:=term6a})
  IO.println s!"kernel verified {sn6}"
  IO.println s!"type {ty6a}"
  IO.println s!"proof {term6a}"
  let big := mkApp old (mkApp (mkConst `RectangularH3.Upper.Ridge.final668) P)
  let pairs := mkApp old (mkApp (mkConst `RectangularH3.Upper.Link.parityScope) P)
  let goal4 := mkForall `P .default scope (mkApp2 (mkConst `Iff) (mkApp old P) big)
  let term4 := mkLambda `P .default scope <| mkAppN (mkConst `RectangularH3.Upper.Ridge.finish668)
    ((roots.map fun n=>mkConst n) ++ #[pay,swap,P,hard])
  let res := `RectangularH3.Upper.Link.actualReduced668
  let .ok actual ← pure (Kernel.check env {} term4) | throw (IO.userError "type failure for actual U4 split")
  let .ok true ← pure (Kernel.isDefEq env {} actual goal4) | throw (IO.userError s!"U4 type mismatch {actual} {goal4}")
  env ← checkedAdd env (.thmDecl {name:=res,levelParams:=[],type:=goal4,value:=term4})
  IO.println s!"kernel verified {res}"
  IO.println s!"type {goal4}"
  IO.println s!"proof {term4}"
  (← IO.getStdout).flush
  let out := mkLambda `a .default tp <| mkLambda `b .default tp <| mkLambda `c .default tp <|
    mkAppN (mkConst `RectangularH3.Upper.Ridge.high668) (#[a,b,c] ++ (roots.map fun n=>mkConst n))
  let .ok tyout := Kernel.check env {} out | throw (IO.userError "high grid failed")
  let onm := `RectangularH3.Upper.Link.actualHighGrid668
  env ← checkedAdd env (.thmDecl {name:=onm,levelParams:=[],type:=tyout,value:=out})
  IO.println s!"kernel verified {onm}"
  IO.println s!"type {tyout}"
  IO.println s!"proof {out}"
  let gd := mkLambda `a .default tp <| mkLambda `b .default tp <| mkLambda `c .default tp <|
    mkApp4 (mkConst `RectangularH3.Upper.Link.grid625) a b c geom
  let .ok gty := Kernel.check env {} gd | throw (IO.userError "grid failure")
  let gnm := `RectangularH3.Upper.Link.actualGrid625
  env ← checkedAdd env (.thmDecl {name:=gnm,levelParams:=[],type:=gty,value:=gd})
  IO.println s!"kernel verified {gnm}"
  IO.println s!"type {gty}"
  let goalP := mkForall `P .default scope pairs
  let termP := mkLambda `P .default scope <| mkApp3 (mkConst `RectangularH3.Upper.Link.parityAll) geom P hard
  let resP := `RectangularH3.Upper.Link.actualBoth625
  let .ok tyP ← pure (Kernel.check env {} termP) | throw (IO.userError "type failure on odd branch")
  let .ok true ← pure (Kernel.isDefEq env {} tyP goalP) | throw (IO.userError "odd scope mismatch")
  env ← checkedAdd env (.thmDecl {name:=resP,levelParams:=[],type:=goalP,value:=termP})
  IO.println s!"kernel verified {resP}"
  IO.println s!"type {goalP}"
  IO.println s!"proof {termP}"
  let term6 := mkLambda `a .implicit tp <| mkLambda `b .implicit tp <| mkLambda `c .implicit tp <|
    mkApp5 (mkConst `RectangularH3.Upper.Link.through61) a b c geom (mkConst nm)
  let .ok goal6 := Kernel.check env {} term6 | throw (IO.userError "type failure for sixth band")
  let res6 := `RectangularH3.Upper.Link.actualGridThrough61
  env ← checkedAdd env (.thmDecl {name:=res6,levelParams:=[],type:=goal6,value:=term6})
  IO.println s!"kernel verified {res6}"
  IO.println s!"type {goal6}"
  IO.println s!"proof {term6}"
  let proj := mkProj `And 0 (mkProj `And 0 (mkConst nm))
  let .ok goal5 := Kernel.check env {} proj | throw (IO.userError "failed to project first band")
  let res5 := `RectangularH3.Upper.Link.actualGridTest62
  env ← checkedAdd env (.thmDecl {name:=res5,levelParams:=[],type:=goal5,value:=proj})
  IO.println s!"kernel verified {res5}"
  IO.println s!"type {goal5}"
  (← IO.getStdout).flush
  let all := mkApp2 (mkConst `RectangularH3.Upper.Ridge.all681)
    (mkConst `RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753)
    (mkConst `RectangularH3.Bank29.offer91)
  let .ok tall := Kernel.check env {} all | throw (IO.userError "physical plan failed")
  let an := `RectangularH3.Upper.Link.actualAll681
  let h ← checkedAdd env (.thmDecl {name:=an,levelParams:=[],type:=tall,value:=all})
  unless h.contains an do throw (IO.userError "missing actual theorem")
  IO.println s!"kernel verified {an}"
  IO.println s!"type {tall}"
  IO.println s!"proof {all}"
  IO.println "completed"
  (← IO.getStdout).flush
  writeModule h "Actual683.olean" false
  IO.println "saved"
