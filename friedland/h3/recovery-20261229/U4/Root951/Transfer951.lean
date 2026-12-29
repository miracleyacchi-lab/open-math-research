import Lean.Environment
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

def main (args:List String) : IO Unit := do
  initSearchPath (←findSysroot)
  let mut db:DB:={}
  for file in (←IO.FS.lines (args.headD "s951")) do
    let (m,_) ← readModuleData file
    for ci in m.constants do db:=db.insert ci.name ci
  let old := `RectangularH3.Unified269.residual
  let env ← importModules #[{module:=`Root950}] {} 0 (leakEnv:=true) (loadExts:=false)
  unless !(env.contains old) do throw (IO.userError "old residual already present")
  let key := `RectangularH3.Backwards107.YearEnd.RootPortFourth198
  let .defnInfo d ← getC db key | throw (IO.userError "missing port")
  let some (.defnInfo actual) := env.find? key | throw (IO.userError "missing base port")
  unless d.type==actual.type && d.value==actual.value do throw (IO.userError "port mismatch")
  let e ← insertAll db (env.setMainModule `Remainder269) old
  let .defnInfo x ← getC db old | throw (IO.userError "no old definition")
  let some (.defnInfo y) := e.find? old | throw (IO.userError "no new definition")
  unless x.type==y.type && x.value==y.value do throw (IO.userError "residual mismatch")
  unless !(e.contains `RectangularH3.Unified269.exactRoot) do throw (IO.userError "unexpected root")
  writeModule e "Remainder269.olean" false
  IO.println s!"Kernel checked original {old}, type and body match."
