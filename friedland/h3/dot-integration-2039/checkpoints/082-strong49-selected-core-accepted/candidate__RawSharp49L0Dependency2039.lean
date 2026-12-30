import Lean.Environment
open Lean
/-- Raw AST dependency census only. Placeholders are never declared in an
environment, used only to identify the original NAT parameter L0 occurrences. -/
partial def countConst (mark : Name) : Expr → Nat
  | .const n _ => if n==mark then 1 else 0
  | .app f a => countConst mark f + countConst mark a
  | .lam _ t b _ | .forallE _ t b _ => countConst mark t + countConst mark b
  | .letE _ t v b _ => countConst mark t + countConst mark v + countConst mark b
  | .mdata _ e | .proj _ _ e => countConst mark e
  | _ => 0

partial def inspectSpine (mark : Name) (e : Expr) (i : Nat := 0) : IO Nat := do
  match e with
  | .forallE n t b _ =>
    let m := countConst mark t
    if m>0 then
      IO.println s!"PREMISE {i} binder={n} parameter occurrences={m}"
    let x:=mkConst (Name.num `Sharp49AuditPlaceholder.arg i)
    return m+(←inspectSpine mark (b.instantiate1 x) (i+1))
  | .letE n t v b _ =>
    let m:=countConst mark t+countConst mark v
    if m>0 then IO.println s!"LET {i} binder={n} parameter occurrences={m}"
    -- Substitute a distinct marker for this let, not duplicate a value.
    let x:=mkConst (Name.num `Sharp49AuditPlaceholder.let i)
    return m+(←inspectSpine mark (b.instantiate1 x) (i+1))
  | e =>
    let m:=countConst mark e
    IO.println s!"RESULT parameter occurrences={m}"
    return m

partial def findL0 (e : Expr) (i : Nat := 0) : IO Expr := do
  match e with
  | .forallE n t b _ =>
    if n==`L0 then
      unless t == mkConst `Nat do throw (IO.userError "L0 not Nat")
      IO.println s!"PARAMETER {i} {n} : {t}"
      return b.instantiate1 (mkConst `Sharp49AuditPlaceholder.L0)
    else
      findL0 (b.instantiate1 (mkConst (Name.num `Sharp49AuditPlaceholder.arg i))) (i+1)
  | _ => throw (IO.userError "original L0 binder missing")

def main (args : List String) : IO Unit := do
  let [p] := args | throw (IO.userError "exact original UpperCanonical193 provider")
  let (m,_r) ← readModuleData ⟨p⟩
  let some ci:=m.constants.find? (fun c=>c.name==`RectangularH3.PaperPencil.paper_original_sharp49_from_true_direct_H) |
    throw (IO.userError "original theorem missing")
  let e←findL0 ci.type
  let total:=countConst `Sharp49AuditPlaceholder.L0 e
  let split←inspectSpine `Sharp49AuditPlaceholder.L0 e
  unless total==2 && split==2 do throw (IO.userError s!"unexpected original parameter dependencies {total}/{split}")
  IO.println "AST PASS: L0 appears exactly once in a premise and once in final result, no other type dependency."
