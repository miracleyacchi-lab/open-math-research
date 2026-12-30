import Lean.Environment
open Lean

/-- Serialized AST equality only. This does NOT recheck the archived proof bodies. -/
def getC (cs : Array ConstantInfo) (n : Name) : IO ConstantInfo :=
  match cs.find? (fun c => c.name == n) with
  | some c => pure c
  | none => throw (IO.userError s!"missing {n}")
def checkExpr (label : String) (actual expected : Expr) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"mismatch {label}\nactual: {actual}\nexpected: {expected}")
  IO.println s!"EXACT SERIALIZED AST {label}"
def checkThm (cs : Array ConstantInfo) (n : Name) (type : Expr) : IO Unit := do
  let .thmInfo t ← getC cs n | throw (IO.userError s!"not theorem {n}")
  unless t.levelParams.isEmpty do throw (IO.userError s!"unexpected universes {n}")
  checkExpr n.toString t.type type
  for k in t.value.getUsedConstants do
    if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains k then
      throw (IO.userError s!"banned direct constant {k} in {n}")
  IO.println s!"archived theorem direct dependencies {n}: {t.value.getUsedConstants.size} (not transitive axiom audit)"

def main (args : List String) : IO Unit := do
  let [p] := args | throw (IO.userError "need JoinedV1270.olean")
  let (md,r) ← readModuleData ⟨p⟩
  let _keep := r
  let c := mkConst
  let and := mkApp2 (c `And)
  let iff := mkApp2 (c `Iff)
  let s := mkApp (c `RectangularH3.U2Sector40.trim1112) <|
    mkApp3 (c `RectangularH3.Reduction980.tail1098)
      (c `RectangularH3.U2Sector40.bounds1086)
      (c `RectangularH3.U2Sector40.region1086)
      (c `RectangularH3.U2Sector40.further1094)
  let rest := mkApp (c `RectangularH3.Reduction980.secondPort1113)
      (mkApp (c `RectangularH3.Reduction980.after1267) s)
  let original := c `RectangularH3.Reduction980.originalSecond
  let f := c `RectangularH3.Reduction980.finite1275
  let oldF := mkApp (c `RectangularH3.Reduction980.finite1160) (c `RectangularH3.Reduction980.done1161)
  let exact := c `RectangularH3.H3Exact
  let official := c `RectangularH3.Upper.Ridge.Verified950.H3
  checkThm md.constants `RectangularH3.Unified269.second1270 (iff original rest)
  checkThm md.constants `RectangularH3.Unified269.exact1270 (iff exact (and rest oldF))
  checkThm md.constants `RectangularH3.Unified269.official1270 (iff official (and rest oldF))
  checkThm md.constants `RectangularH3.Unified269.finiteEq1275 (iff oldF f)
  checkThm md.constants `RectangularH3.Unified269.exact1275 (iff exact (and rest f))
  checkThm md.constants `RectangularH3.Unified269.official1275 (iff official (and rest f))
  let box := mkApp (c `RectangularH3.Backwards107.YearEnd.Box193)
  let narrow := mkApp2 (c `RectangularH3.Reduction980.box1160)
  let fa := box <| narrow (c `RectangularH3.Reduction980.done1275) <|
    narrow (c `RectangularH3.Reduction980.done1161) (c `RectangularH3.Reduction980.pendingFA)
  let fb := box <| narrow (c `RectangularH3.Reduction980.done1275) <|
    narrow (c `RectangularH3.Reduction980.done1161) (c `RectangularH3.Reduction980.pendingFB)
  let .defnInfo d ← getC md.constants `RectangularH3.Reduction980.finite1275 |
    throw (IO.userError "finite1275 not def")
  checkExpr "finite1275 exact value" d.value (and fa fb)
  checkExpr "finite1275 exact type" d.type (mkSort .zero)
  IO.println "RAW TYPE AUDIT PASS; archive kernel evidence separate, no new proof closure."
