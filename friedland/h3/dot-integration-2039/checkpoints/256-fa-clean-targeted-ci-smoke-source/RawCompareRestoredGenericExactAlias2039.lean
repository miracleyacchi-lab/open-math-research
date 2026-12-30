import Lean.Environment
open Lean

/-! SOURCE ONLY, independent raw readback, no project import or replay.
    Require literal name-bound level parameters, exact type AST, and a
    proof value equal to the single original constant with these levels. -/
def origName : Name := `RectangularH3.FA2039S.grid_of_actual_receiver_witnesses2039
def newName : Name := `DotRestoredFA1335GenericExactAlias2039

def main (args : List String) : IO Unit := do
  let [origPath,aliasPath] := args | throw (IO.userError "need restored original C and generated alias objects")
  let (om,ro) ← readModuleData ⟨origPath⟩
  let (am,ra) ← readModuleData ⟨aliasPath⟩
  let _keep1 := ro
  let _keep2 := ra
  let mut orig : Option ConstantInfo := none
  let mut ali : Option ConstantInfo := none
  for ci in om.constants do
    if ci.name == origName then orig := some ci
  for ci in am.constants do
    if ci.name == newName then ali := some ci
  let some (.thmInfo o) := orig | throw (IO.userError "original raw theorem absent")
  let some (.thmInfo a) := ali | throw (IO.userError "alias raw theorem absent")
  unless am.constants.size == 1 do throw (IO.userError s!"unexpected alias module own declarations {am.constants.size}")
  unless o.levelParams == a.levelParams && o.type == a.type do
    throw (IO.userError "literal level/type AST mismatch")
  unless a.value == Expr.const origName (o.levelParams.map Level.param) do
    throw (IO.userError "alias value not exact original theorem Const")
  IO.println "RAW EXACT ALIAS LEVEL PARAMS AND TYPE AST PASS; ORIGINAL CONST VALUE PASS; own declarations=1"
