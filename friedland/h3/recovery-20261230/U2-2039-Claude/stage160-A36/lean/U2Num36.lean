import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list36 (b d:Nat):Prop:=
  (b=36 ∧ d=10) ∨
  (b=37 ∧ d=9) ∨
  (b=37 ∧ d=10) ∨
  (b=38 ∧ d=10) ∨
  (b=39 ∧ d=10) ∨
  (b=45 ∧ d=10) ∨
  (b=46 ∧ d=10) ∨
  (b=47 ∧ d=10) ∨
  (b=48 ∧ d=10)
instance dec36 (b d:Nat):Decidable (list36 b d):=by unfold list36;infer_instance

theorem run36:Bare55.search157 36
    (fun b d=>exclude160 36 b d || decide (list36 b d))=true:=by decide +kernel
#print axioms run36

theorem colour36x36x1064:arbitraryColourPlanHit2135 36 36 1064:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact36x45x1358 (st:Strict 36 45 1358):GridSpan 36 45 1358 (expected 36 45 1358):=by
  apply exact75 (j:=9) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour36x46x1392:arbitraryColourPlanHit2135 36 46 1392:=by
  apply colour160 (d:=10) (w:=9) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
