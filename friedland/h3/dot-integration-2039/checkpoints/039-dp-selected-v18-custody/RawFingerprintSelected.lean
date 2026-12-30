import Lean.Environment
open Lean
/-- Serialize exact raw declaration type/value representations for fingerprinting only. -/
def val : ConstantInfo → Option Expr
| .defnInfo a => some a.value
| .thmInfo a => some a.value
| .opaqueInfo a => some a.value
| _ => none
def main (args : List String) : IO Unit := do
  let [p,n] := args | throw (IO.userError "object and exact FQN required")
  let (m,_r) ← readModuleData ⟨p⟩
  let some ci := m.constants.find? (fun c => c.name==n.toName) | throw (IO.userError s!"missing {n}")
  IO.println "BEGIN_LEVELS"
  IO.println (reprStr ci.levelParams)
  IO.println "END_LEVELS"
  IO.println "BEGIN_TYPE"
  IO.println (reprStr ci.type)
  IO.println "END_TYPE"
  IO.println "BEGIN_VALUE"
  IO.println (reprStr (val ci))
  IO.println "END_VALUE"
