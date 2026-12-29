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

def breakAnd (p:Expr) : IO (Expr × Expr) := do
  unless p.isAppOfArity `And 2 do throw (IO.userError "not a conjunction")
  pure (p.appFn!.appArg!,p.appArg!)

def acceptGoal (env:Environment) (nm:Name) (goal proof:Expr) : IO Environment := do
  let .ok ty := Kernel.check env {} proof | throw (IO.userError s!"ill-typed proof at {nm}")
  let .ok true := Kernel.isDefEq env {} ty goal | throw (IO.userError s!"wrong type at {nm}")
  let e ← checkedAdd env (.thmDecl {name:=nm,levelParams:=[],type:=goal,value:=proof})
  IO.println s!"KERNEL OK {nm} : {goal}"
  return e

def main (args : List String) : IO Unit := do
  initSearchPath (←findSysroot)
  let [src,manifest,dir,oldFile] := args | throw (IO.userError "expected parent, module list, objects directory, original U4 object")
  let e ← importModules #[{module:=src.toName}] {} 0 (leakEnv:=true) (loadExts:=false)
  let present := Std.HashSet.ofArray e.header.moduleNames
  let mut db : DB := {}
  let mut count := 0
  for name in (←IO.FS.lines manifest) do
    if present.contains name.toName then continue
    let (m,_) ← readModuleData (dir ++ "/" ++ name ++ ".olean")
    for v in m.constants do
      db:=db.insert v.name v
    count:=count+1
  IO.println s!"BASE {src}, {present.size} imports, {count} files, {db.size} declarations for selection"
  (←IO.getStdout).flush
  let old := `RectangularH3.Backwards107.YearEnd.RootPortFourth198
  let (orig,_) ← readModuleData oldFile
  let some (.defnInfo a) := orig.constants.find? (fun ci=>ci.name==old) | throw (IO.userError "original port missing")
  let some (.defnInfo b) := e.find? old | throw (IO.userError "base port missing")
  unless a.type==b.type && a.value==b.value do throw (IO.userError "base port differs")
  let mut env := e.setMainModule `ProofTransfer950
  let f := `RectangularH3.Upper.Ridge.fourth949
  if env.contains f then throw (IO.userError "base already contains solution")
  env ← insertAll db env f
  let scope := mkConst `RectangularH3.Backwards107.Scope
  let g := mkForall `P .default scope (mkApp (mkConst old) (mkBVar 0))
  env ← acceptGoal env `ProofTransfer950.fourth g (mkConst f)
  let project := `RectangularH3.Upper.Ridge.Verified950.project
  env ← insertAll db env project
  let some (.defnInfo r) := env.find? `RectangularH3.Unified269.residual
    | if src=="Root269" then throw (IO.userError "no residual") else
        IO.println "U4 ONLY. No old root assumed."
        return
  let (u2,t) ← breakAnd r.value
  let (u4,z) ← breakAnd t
  let (fa,v) ← breakAnd z
  let (fb,fc) ← breakAnd v
  unless u4.isAppOfArity old 1 do throw (IO.userError "unexpected fourth conjunct")
  let prop := mkApp2 (mkConst `And) u2 z
  let iff4 := mkApp2 (mkConst `Iff) (mkConst `RectangularH3.H3Exact) prop
  let original := mkConst `RectangularH3.Unified269.exactRoot
  let proof := mkAppN (mkConst project) #[u4.appArg!,u2,fa,fb,fc,original]
  let _ ← acceptGoal env `ProofTransfer950.fourInputs iff4 proof
  IO.println "KERNEL OK old exactRoot + U4 to four inputs"
