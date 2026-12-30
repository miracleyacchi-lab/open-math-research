import Lean.Environment
open Lean
def getC (cs : Array ConstantInfo) (n : Name) : IO ConstantInfo :=
  match cs.find? (fun c => c.name == n) with
  | some c => pure c
  | none => throw (IO.userError s!"missing {n}")
def exactExpr (label : String) (a b : Expr) : IO Unit := do
  unless a == b do throw (IO.userError s!"serialized AST mismatch {label}\nactual {a}\nexpected {b}")
  IO.println s!"EXACT ACCEPTED SERIALIZED AST {label}"
def main (args : List String) : IO Unit := do
  let [np,gp] := args | throw (IO.userError "need accepted Narrow and FA Guard oleans")
  let (m,r) ← readModuleData ⟨np⟩
  let (g,s) ← readModuleData ⟨gp⟩
  let _keep := [r,s]
  let c := mkConst
  let box := mkApp (c `RectangularH3.Backwards107.YearEnd.Box193)
  let cut := mkApp2 (c `RectangularH3.Reduction980.box1160)
  let preA := cut (c `RectangularH3.Reduction980.done1161) (c `RectangularH3.Reduction980.pendingFA)
  let preB := cut (c `RectangularH3.Reduction980.done1161) (c `RectangularH3.Reduction980.pendingFB)
  let scopeA := cut (c `RectangularH3.Reduction980.done1275) preA
  let scopeB := cut (c `RectangularH3.Reduction980.done1275) preB
  let a := c `RectangularH3.DotFiniteNarrow2039.PFA
  let b := c `RectangularH3.DotFiniteNarrow2039.PFB
  let f := c `RectangularH3.Reduction980.finite1275
  let predecessor := mkApp (c `RectangularH3.Reduction980.finite1160) (c `RectangularH3.Reduction980.done1161)
  let .defnInfo da ← getC m.constants `RectangularH3.DotFiniteNarrow2039.PFA | throw (IO.userError "PFA not definition")
  let .defnInfo db ← getC m.constants `RectangularH3.DotFiniteNarrow2039.PFB | throw (IO.userError "PFB not definition")
  exactExpr "PFA actual scope" da.value scopeA
  exactExpr "PFB actual scope" db.value scopeB
  let thms := [`RectangularH3.DotFiniteNarrow2039.box193_mono,`RectangularH3.DotFiniteNarrow2039.box193_of_guardedSpan,
    `RectangularH3.DotFiniteNarrow2039.finite1275_type,`RectangularH3.DotFiniteNarrow2039.FA_of_old,`RectangularH3.DotFiniteNarrow2039.FB_of_old,
    `RectangularH3.DotFiniteNarrow2039.finite1275_intro,`RectangularH3.DotFiniteNarrow2039.box193_done1275_inert,
    `RectangularH3.DotFiniteNarrow2039.FA_pre1275_iff,`RectangularH3.DotFiniteNarrow2039.FB_pre1275_iff,
    `RectangularH3.DotFiniteNarrow2039.finite1275_iff_previous,`RectangularH3.DotFiniteNarrow2039.finite1275_of_pay]
  for n in thms do
    let .thmInfo t ← getC m.constants n | throw (IO.userError s!"not theorem {n}")
    IO.println s!"ACCEPTED RAW TYPE {n} : {t.type}"
  let gs := [`RectangularH3.Reduction980.fa_width2039,`RectangularH3.Reduction980.fa_guard_of_window2039,
    `RectangularH3.Reduction980.fa_not_ready2039,`RectangularH3.Reduction980.fa_not_done2039,`RectangularH3.Reduction980.fa_guard2039]
  for n in gs do
    let .thmInfo t ← getC g.constants n | throw (IO.userError s!"not theorem {n}")
    IO.println s!"ACCEPTED RAW TYPE {n} : {t.type}"
  let eqTy := mkApp3 (mkConst `Eq [.succ .zero]) (mkSort .zero) f (mkApp2 (c `And) (box a) (box b))
  let .thmInfo tf ← getC m.constants `RectangularH3.DotFiniteNarrow2039.finite1275_type | throw (IO.userError "not finite theorem")
  exactExpr "finite1275_type" tf.type eqTy
  let .thmInfo ta ← getC m.constants `RectangularH3.DotFiniteNarrow2039.FA_pre1275_iff | throw (IO.userError "not FA iff")
  let .thmInfo tb ← getC m.constants `RectangularH3.DotFiniteNarrow2039.FB_pre1275_iff | throw (IO.userError "not FB iff")
  let .thmInfo tp ← getC m.constants `RectangularH3.DotFiniteNarrow2039.finite1275_iff_previous | throw (IO.userError "not finite iff")
  exactExpr "FA_pre1275_iff" ta.type (mkApp2 (c `Iff) (box a) (box preA))
  exactExpr "FB_pre1275_iff" tb.type (mkApp2 (c `Iff) (box b) (box preB))
  exactExpr "finite1275_iff_previous" tp.type (mkApp2 (c `Iff) f predecessor)
  IO.println "RAW ACCEPTED SCOPE/TYPE AUDIT PASS; proof bodies already separately strict/K verified"
