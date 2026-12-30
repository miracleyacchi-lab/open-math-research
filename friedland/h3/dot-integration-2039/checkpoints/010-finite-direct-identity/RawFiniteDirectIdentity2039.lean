import Lean.Environment
open Lean

def findC (cs : Array ConstantInfo) (n : Name) : IO ConstantInfo :=
  match cs.find? (fun c => c.name == n) with
  | some c => pure c
  | none => throw (IO.userError s!"missing {n}")

def sameExpr (n : Name) (label : String) (a b : Expr) : IO Unit := do
  unless a == b do throw (IO.userError s!"{n}: {label} raw AST mismatch")

def main (args : List String) : IO Unit := do
  let p::q::names := args | throw (IO.userError "need direct and joined paths, names")
  let (a,ra) ← readModuleData ⟨p⟩
  let (b,rb) ← readModuleData ⟨q⟩
  let _keep := [ra,rb]
  for k in names do
    let n := k.toName
    let l ← findC a.constants n
    let r ← findC b.constants n
    unless l.levelParams == r.levelParams do throw (IO.userError s!"{n}: universe mismatch")
    unless !l.isUnsafe && !r.isUnsafe do throw (IO.userError s!"{n}: unsafe")
    sameExpr n "type" l.type r.type
    match l,r with
    | .defnInfo d,.defnInfo e => sameExpr n "definition value" d.value e.value
    | .thmInfo d,.thmInfo e => sameExpr n "theorem proof value" d.value e.value
    | _,_ => throw (IO.userError s!"{n}: unexpected constant kind")
    IO.println s!"EXACT DIRECT/JOINED TYPE+VALUE {n}"
  IO.println "PASS serialized direct/joined identity (no new kernel replay)"
