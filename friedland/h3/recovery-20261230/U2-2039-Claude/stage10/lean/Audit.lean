import Lean
open Lean

def bad : List Name := [`RectangularH3.V24Central.incoming, `RectangularH3.V24Central.sendTo,
  `RectangularH3.V24Central.Piece.main, `RectangularH3.V24Central.Piece.tail, `RectangularH3.V24Central.Piece.which]
def pre : Name := `ClaudeAuditU4

def ren (n : Name) : Name := if bad.contains n then pre ++ n else n
def renE (e : Expr) : Expr := e.replace fun x => match x with
  | .const n us => if bad.contains n then some (.const (ren n) us) else none
  | _ => none

def checkedAdd (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 0 500000 d none (doCheck:=true) with
  | .ok e => return e
  | .error _ => throw <| IO.userError s!"kernel rejected {d.getNames}"

partial def addMissing (db : Std.HashMap Name ConstantInfo) (env : Environment) (n : Name) : IO Environment := do
  let tgt := ren n
  if env.contains tgt then return env
  let some ci := db[n]? | throw <| IO.userError s!"not in U4 module data: {n}"
  let mut e := env
  for x in ci.getUsedConstantsAsSet do
    if x != n then e ← addMissing db e x
  let d ← match ci with
    | .defnInfo v => pure <| Declaration.defnDecl {v with name := tgt, type := renE v.type, value := renE v.value, all := [tgt]}
    | .thmInfo v => pure <| Declaration.thmDecl {v with name := tgt, type := renE v.type, value := renE v.value, all := [tgt]}
    | _ => throw <| IO.userError s!"unexpected kind {n}"
  let e2 ← checkedAdd e d
  IO.println s!"added {tgt}"
  return e2

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  -- U4 copy: module data of Flow738 and every module it imports that lies in arch/u4/flat
  let (m, _) ← readModuleData args[0]!
  let mut db : Std.HashMap Name ConstantInfo := {}
  for ci in m.constants do db := db.insert ci.name ci
  let env ← importModules #[{module := `JoinedClaudeH}] {} 0 (leakEnv := true) (loadExts := false)
  let mut env := env
  -- the inductive Piece and its constructors must be identical in both
  for n in [`RectangularH3.V24Central.Piece, `RectangularH3.V24Central.MarkRow] do
    match env.find? n, db[n]? with
    | some x, some y => IO.println s!"{n} identical type: {x.type == y.type}"
    | _, _ => IO.println s!"{n} missing in one side"
  for n in bad do
    env ← addMissing db env n
  let mut allOk := true
  for n in bad do
    let ty := (env.find? n).get!.type
    let ok1 := (Kernel.isDefEq env {} (.const n []) (.const (ren n) [])) matches .ok true
    let lvls := (env.find? n).get!.levelParams
    let us := lvls.map Level.param
    let ok := (Kernel.isDefEq env {} (.const n us) (.const (ren n) us)) matches .ok true
    IO.println s!"DEFEQ {n} ~ {ren n} : {ok} (levels {lvls.length}, {ok1})"
    allOk := allOk && ok
    -- certify `n = copy` by `Eq.refl` (the kernel checks the definitional equality)
    let lhs := Expr.const n us
    let rhs := Expr.const (ren n) us
    let thmName := `ClaudeAuditU4.eq ++ n
    let mut done := false
    for lv in [Level.succ Level.zero, Level.succ (Level.succ Level.zero), Level.zero] do
      if done then continue
      let eqTy := mkApp3 (.const ``Eq [lv]) ty lhs rhs
      let pf := mkApp2 (.const ``Eq.refl [lv]) ty lhs
      match env.addDeclCore 0 500000 (.thmDecl {name := thmName, levelParams := lvls, type := eqTy, value := pf}) none (doCheck := true) with
      | .ok e => env := e; done := true; IO.println s!"KERNEL OK {thmName} : {n} = {ren n}"
      | .error _ => pure ()
    unless done do throw <| IO.userError s!"could not certify {n}"
  IO.println s!"ALL DEFEQ {allOk}"
  writeModule (env.setMainModule `JoinedClaudeAudit) "JoinedClaudeAudit.olean" false
  IO.println "Module saved."
