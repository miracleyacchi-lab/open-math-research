import Lean.Environment
open Lean

def roots : Array Name := #[`RectangularH3.Backwards107.NativeFixedFull75Ledger1451,`RectangularH3.Backwards107.actual_two_rotations_into_original_full75_hit1452,`RectangularH3.Backwards107.full75Grid193,`RectangularH3.Backwards107.rosterFull75ActualHit1353,`RectangularH3.Backwards107.x3_actual_long_capacity1037,`RectangularH3.Backwards107.x3_common_offset0031,`RectangularH3.Backwards107.x3_native_flow_counts0031,`RectangularH3.EarlyResidue47.carry.eq_2,`RectangularH3.EarlyTransport46.balancedOwner100,`RectangularH3.EarlyTransport46.balanced_owner_bounds100,`RectangularH3.EarlyTransport46.balanced_owner_pair_bounds100,`RectangularH3.EarlyTransport46.thirdDegree100,`RectangularH3.PaperPencil.QOne840.actualReversedMonomialTape1554.eq_2,`RectangularH3.PaperPencil.QOne840.deliveredSource1554.eq_2,`RectangularH3.PaperPencil.QOne842.q1PhysicalRead1445.eq_2,`RectangularH3.PaperPencil.QOne842.q1PhysicalValid1445.eq_2,`RectangularH3.PaperPencil.QOne842.truePhysicalFiniteHistory1558.eq_2,`RectangularH3.PaperPencil.actual_k2_flux68,`RectangularH3.PaperPencil.actual_same_C68_is_cyclic_and_has_81,`RectangularH3.PaperPencil.nativeSupplyU6,`RectangularH3.PaperPencil.nativeZtoTwoU6,`RectangularH3.PaperPencil.native_S738,`RectangularH3.PaperPencil.native_Zplus2_738,`RectangularH3.PaperPencil.native_periodic_reduce738,`RectangularH3.PaperPencil.native_rank_slack_738,`RectangularH3.PaperPencil.original_C68,`RectangularH3.PaperPencil.original_C68.eq_2,`RectangularH3.PaperPencil.original_ruler_rotate_fin738,`RectangularH3.PaperPencil.original_signed_flux_equals_S_minus_Z738,`RectangularH3.PaperPencil.ruler_fin_value738,`RectangularH3.PaperPencil.true_original_next_two_cyclic_K854,`RectangularH3.PaperPencil.true_original_skipped_cyclic_owner854,`RectangularH3.PaperPencil.true_wide_central_854,`RectangularH3.PaperPencil.two_receivers_from_single_residual738,`RectangularH3.ShortPencil.Wide.localMatrix.eq_2,`RectangularH3.ShortPencil.Wide.xx.eq_2,`RectangularH3.ShortPencil.Wide.yy.eq_2,`RectangularH3.ShortPencil.pencil.eq_2,`RectangularH3.ShortPencil.xPattern.eq_2,`RectangularH3.ShortPencil.yPattern.eq_2,`RectangularH3.X2.LongMarkedPhysical1550.a0,`RectangularH3.X2.LongStarlessJPhysical0031.a0,`RectangularH3.X2.actualH0MarkNumerator0203.eq_2,`RectangularH3.X2.actualPowerSeriesBasicHorner1607.eq_2,`RectangularH3.X2.hornerPoly0203.eq_2,`RectangularH3.X2.hornerPrefix0203.eq_2,`RectangularH3.X2.literalCoreColumn0134.eq_2,`RectangularH3.X2.primaryColumn0134.eq_2,`RectangularH3.X2.primaryLoc0330.eq_2,`RectangularH3.X2.primarySecond0330.eq_2,`RectangularH3.X2.secondaryColumn0134.eq_2,`RectangularH3.X2.shortFullMenu0711.eq_2,`RectangularH3.evenDivisorDependency1225.eq_2,`RectangularH3.tangentMatrix.eq_2]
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

def baseMods : Array Name := #[`Bounds736, `Final668, `Mathlib.Analysis.Calculus.ContDiff.Operations,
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
  let core : Array Import := #[{module:=`Bounds736},{module:=`Final668}]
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
  let mut env := e.setMainModule `Central737
  for n in roots do
    env ← insertAll db env n
    IO.println s!"replayed root {n}"
    (← IO.getStdout).flush
  writeModule env "Central737.olean" false
