import Lean.Environment
open Lean

def getC (xs : Array ConstantInfo) (n : Name) : IO ConstantInfo := do
  let some ci := xs.find? (fun c => c.name == n) | throw (IO.userError s!"missing raw {n}")
  return ci

def rawDef (xs : Array ConstantInfo) (n : Name) : IO Expr := do
  let .defnInfo v ← getC xs n | throw (IO.userError s!"not definition {n}")
  return v.value

def stepLam (e x : Expr) : IO Expr := do
  let .lam _ _ body _ := e | throw (IO.userError "expected lambda")
  return body.instantiate1 x

def same (label : String) (x y : Expr) : IO Unit := do
  unless x == y do throw (IO.userError s!"AST discrepancy {label}\nactual {x}\nexpected {y}")
  IO.println s!"EXACT AST {label}"

def main (args : List String) : IO Unit := do
  let [f,p,g] := args | throw (IO.userError "need accepted F, new dispatcher and new old-guard raw objects")
  let (fm,fr) ← readModuleData ⟨f⟩
  let (dm,dr) ← readModuleData ⟨p⟩
  let (gm,gr) ← readModuleData ⟨g⟩
  let _keep := [fr,dr,gr]
  -- Name placeholders are used only for structural AST comparison after
  -- instantiating lambda/forall binders, never added to an environment.
  let b := mkConst `DotFiniteAuditPlaceholder.B
  let pay := mkConst `DotFiniteAuditPlaceholder.P
  let mut orig ← stepLam (←rawDef fm.constants `RectangularH3.Backwards107.YearEnd.Box193) b
  let mut cover ← stepLam (←stepLam (←rawDef dm.constants `RectangularH3.DotFiniteNarrow2039.GuardedCover2039) b) pay
  let mut binders : Array Expr := #[]
  for i in List.range 10 do
    let .forallE _ u v bi := orig | throw (IO.userError s!"original missing binder {i}")
    let .forallE _ x y bj := cover | throw (IO.userError s!"cover missing binder {i}")
    same s!"guard binder {i+1}" x u
    unless bi == bj do throw (IO.userError s!"binder visibility mismatch {i}")
    let w := mkConst (Name.num `DotFiniteAuditPlaceholder.x i)
    binders := binders.push w
    orig := v.instantiate1 w
    cover := y.instantiate1 w
  let a := binders[0]!
  let b := binders[1]!
  let r := binders[2]!
  let cH := mkApp3 (mkConst `RectangularH3.Backwards107.smallRankHigh0225) a b r
  same "original literal GridSpan conclusion" orig (mkApp4 (mkConst `RectangularH3.GridSpan) a b cH r)
  same "dispatcher literal paid conclusion (only change)" cover (mkApp3 pay a b cH)
  for (cs,ns) in [
    (dm.constants,[`RectangularH3.DotFiniteNarrow2039.validList2039,`RectangularH3.DotFiniteNarrow2039.box193_of_cover2039,
      `RectangularH3.DotFiniteNarrow2039.FA_of_cover2039,`RectangularH3.DotFiniteNarrow2039.FB_of_cover2039,
      `RectangularH3.DotFiniteNarrow2039.finite1275_of_cover2039]),
    (gm.constants,[`RectangularH3.DotFiniteNarrow2039.fa_pre_no_shared2039,`RectangularH3.DotFiniteNarrow2039.fa_pre_no_twoLite2039,
      `RectangularH3.DotFiniteNarrow2039.pre_no_checkPlan2039,`RectangularH3.DotFiniteNarrow2039.pre_no_acceptsV2039,
      `RectangularH3.DotFiniteNarrow2039.pre_no_earlier_vrow2039])] do
    for n in ns do
      let .thmInfo v ← getC cs n | throw (IO.userError s!"not theorem {n}")
      IO.println s!"RAW THEOREM TYPE {n} : {v.type}"
  IO.println "EXACT ALL GUARDS UNCHANGED; RAW TYPE AUDIT PASS (proof checking separate)"
