import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list34 (b d:Nat):Prop:=
  (b=37 ∧ d=10) ∨
  (b=38 ∧ d=10) ∨
  (b=39 ∧ d=9) ∨
  (b=39 ∧ d=10) ∨
  (b=40 ∧ d=10) ∨
  (b=41 ∧ d=10) ∨
  (b=47 ∧ d=10) ∨
  (b=48 ∧ d=10) ∨
  (b=49 ∧ d=10) ∨
  (b=50 ∧ d=10) ∨
  (b=51 ∧ d=10)
instance dec34 (b d:Nat):Decidable (list34 b d):=by unfold list34;infer_instance

theorem run34:Bare55.search157 34
    (fun b d=>exclude160 34 b d || decide (list34 b d))=true:=by decide +kernel
#print axioms run34

theorem exact34x37x1029 (st:Strict 34 37 1029):GridSpan 34 37 1029 (expected 34 37 1029):=by
  apply exact75 (j:=8) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour34x38x1060:arbitraryColourPlanHit2135 34 38 1060:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact34x47x1339 (st:Strict 34 47 1339):GridSpan 34 47 1339 (expected 34 47 1339):=by
  apply exact75 (j:=9) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour34x48x1370:arbitraryColourPlanHit2135 34 48 1370:=by
  apply colour160 (d:=10) (w:=9) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
