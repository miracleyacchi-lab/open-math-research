import Lean.Environment
open Lean

/-! Source-only exact declaration-value read. No project import. -/
def main (args : List String) : IO Unit := do
  let [original,selected] := args | throw (IO.userError "expected original and selected paths")
  let (orig,_or) ← readModuleData ⟨original⟩
  let (sel,_sr) ← readModuleData ⟨selected⟩
  for n in ["RectangularH3.Backwards107.smallRankLow0225", "RectangularH3.Backwards107.smallRankHigh0225"] do
    let some (.defnInfo x) := orig.constants.find? (fun c => c.name.toString == n)
      | throw (IO.userError s!"missing original exact definition {n}")
    let some (.defnInfo y) := sel.constants.find? (fun c => c.name.toString == n)
      | throw (IO.userError s!"missing selected exact definition {n}")
    unless x.type == y.type && x.value == y.value do
      throw (IO.userError s!"selected type/value differs for {n}")
    IO.println s!"DECL {n}\nTYPE {x.type}\nVALUE {x.value}\nORIGINAL_SELECTED_AST_EQUAL true"
