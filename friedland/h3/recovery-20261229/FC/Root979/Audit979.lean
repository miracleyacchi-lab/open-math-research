import Lean.Environment
open Lean

def atPath (p : String) (k : Name) : IO ConstantInfo := do
  let (m,_) ← readModuleData p
  let some v := m.constants.find? (fun c=>c.name==k) | throw (IO.userError s!"missing {k}")
  return v

def main (args:List String) : IO Unit := do
  let [old, fresh] := args | throw (IO.userError "Root269.olean and Root979.olean required")
  let original ← atPath old `RectangularH3.Unified269.residual
  let .defnInfo residual := original | throw (IO.userError "residual must be a definition")
  let previous ← atPath old `RectangularH3.Unified269.exactRoot
  let current ← atPath fresh `RectangularH3.Unified269.exact979
  let fc ← atPath fresh `RectangularH3.Unified269.fullFC
  let .defnInfo afterFC ← atPath fresh `RectangularH3.Unified269.three979 | throw (IO.userError "missing result")
  let origBox := `RectangularH3.Backwards107.YearEnd.Box193
  let .forallE _ arg ret _ := current.type | throw (IO.userError "wrong signature")
  unless arg == previous.type && ret == mkApp2 (mkConst `Iff) (mkConst `RectangularH3.H3Exact) (mkConst afterFC.name) do
    throw (IO.userError "upstream equivalence differs")
  let mut body:=residual.value
  let mut keys := #[]
  for _ in [:4] do
    unless body.isAppOfArity `And 2 do throw (IO.userError "incorrect original conjunction")
    keys:=keys.push body.appFn!.appArg!
    body:=body.appArg!
  unless body==fc.type && body.isAppOfArity origBox 1 && fc.levelParams.isEmpty do
    throw (IO.userError s!"FC does not match {body} {fc.type}")
  let desired:=mkApp2 (mkConst `And) keys[0]! (mkApp2 (mkConst `And) keys[2]! keys[3]!)
  unless desired==afterFC.value do throw (IO.userError "other clauses changed")
  IO.println s!"MATCH fullFC = original fifth conjunct, {fc.type}"
  IO.println s!"MATCH three979 = original first, third, fourth conjuncts, {desired}"
  IO.println s!"MATCH exact979 premise = type of {previous.name}"
  IO.println "Statement comparison only for the old exactRoot theorem."
