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

def baseMods : Array Name := #[`Sixty, `Mathlib.Analysis.Calculus.ContDiff.Operations,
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
  let core : Array Import := #[{module:=`Sixty}]
  let rest : Array Import := (baseMods.extract 1 baseMods.size).map fun n=>{module:=n}
  let e ← withImporting do
    let (_,st) ← (importModulesCore core .private).run default
    IO.println "Base passed"
    (← IO.getStdout).flush
    let (_,add) ← (importModulesCore rest .exported).run st
    IO.println "Additional public math imports passed"
    (← IO.getStdout).flush
    finalizeImport add (core ++ rest) {} 0 true false .private (isModule:=false)
  IO.println s!"Base {e.header.moduleNames.size} modules"
  (← IO.getStdout).flush
  let extras : Array Name := #[`ContDiffAt.hasStrictFDerivAt,`ContDiff.mul,`HasDerivAt.mul_const,`HasDerivAt.fun_div,`HasDerivAt.congr_simp,`HasDerivAt.fun_sum,`PerfectSpace.not_isolated,`hasDerivAt_id',`CharZero.infinite,`HasFDerivAt.comp_hasDerivAt,`HasStrictFDerivAt.congr_of_eventuallyEq,`ContDiff.contDiffAt,`fderiv,`instPerfectSpace,`hasDerivAt_const_add_iff,`HasStrictFDerivAt.hasFDerivAt,`HasDerivAt.smul_const,`IsAlgClosed.instInfinite,`HasStrictFDerivAt,`HasDerivAt.const_mul,`ContDiff.add,`contDiffAt_pi,`contDiff_apply,`HasDerivAt.unique,`ContDiff,`hasFDerivAt_apply,`ContDiff.continuous,`contDiff_const,`Module.finrank_linearMap,`ContDiffAt,`HasFDerivAt.comp_hasDerivAt_of_eq,`HasDerivAt.congr_of_eventuallyEq,`ContDiffAt.div,`Module.Free.linearMap,`Module.Finite.linearMap,`HasDerivAt,`Complex.isAlgClosed,`HasDerivAt.const_sub,`HasFDerivAt,`HasStrictFDerivAt.map_nhds_eq_of_surj]
  for n in extras do
    unless e.contains n do IO.println s!"reference to check {n}"
  (← IO.getStdout).flush
  let mut env := e.setMainModule `OriginalFour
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
  let narrow := mkConst `RectangularH3.Upper.Link.short
  let big := mkApp old (mkApp (mkConst `RectangularH3.Upper.Link.highScope) P)
  let group := mkApp old (mkApp narrow (mkApp (mkConst `RectangularH3.Upper.Link.groupScope) P))
  let pairs := mkApp old (mkApp narrow (mkApp (mkConst `RectangularH3.Upper.Link.parityScope) P))
  let goal4 := mkForall `P .default scope (mkApp2 (mkConst `Iff) (mkApp old P)
    (mkApp2 (mkConst `And) big (mkApp2 (mkConst `And) group pairs)))
  let geom := mkConst `RectangularH3.Bank29.Fan49.gridPartial
  let term4 := mkLambda `P .default scope <| mkApp4 (mkConst `RectangularH3.Upper.Link.smallFinal)
    geom (mkConst nm) P hard
  let res := `RectangularH3.Upper.Link.actualU4Three
  let .ok actual ← pure (Kernel.check env {} term4) | throw (IO.userError "type failure for actual U4 split")
  let .ok true ← pure (Kernel.isDefEq env {} actual goal4) | throw (IO.userError s!"U4 type mismatch {actual} {goal4}")
  env ← checkedAdd env (.thmDecl {name:=res,levelParams:=[],type:=goal4,value:=term4})
  IO.println s!"kernel verified {res}"
  IO.println s!"type {goal4}"
  IO.println s!"proof {term4}"
  (← IO.getStdout).flush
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
  let _ ← checkedAdd env (.thmDecl {name:=res5,levelParams:=[],type:=goal5,value:=proj})
  IO.println s!"kernel verified {res5}"
  IO.println s!"type {goal5}"
  IO.println "completed"
