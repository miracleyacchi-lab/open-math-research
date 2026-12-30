import Lean.Environment
open Lean
/-- Compare exact serialized declaration values by FQN; no target import. -/
def val : ConstantInfo → Option Expr
| .defnInfo a => some a.value
| .thmInfo a => some a.value
| .opaqueInfo a => some a.value
| _ => none
def kind : ConstantInfo → String
| .defnInfo _ => "def"
| .thmInfo _ => "theorem"
| .opaqueInfo _ => "opaque"
| .inductInfo _ => "inductive"
| .ctorInfo _ => "constructor"
| .recInfo _ => "recursor"
| .axiomInfo _ => "axiom"
| .quotInfo _ => "quot"
def main (args : List String) : IO Unit := do
  let n::paths := args | throw (IO.userError "FQN and candidate object paths required")
  let mut prior : Option ConstantInfo := none
  let mut keep := []
  for p in paths do
    let (m,r) ← readModuleData ⟨p⟩
    keep := r::keep
    let some ci := m.constants.find? (fun c => c.name == n.toName) | throw (IO.userError s!"missing {n} at {p}")
    IO.println s!"FOUND {n} {p} kind={kind ci}"
    if let some a := prior then
      IO.println s!"COMPARE type={a.type == ci.type && a.levelParams == ci.levelParams} value={val a == val ci} kind={kind a == kind ci}"
    else prior:=some ci
  let _keep := keep
