import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list28 (b d:Nat):Prop:=
  (b=28 ∧ d=9) ∨
  (b=28 ∧ d=10) ∨
  (b=28 ∧ d=11) ∨
  (b=29 ∧ d=8) ∨
  (b=29 ∧ d=9) ∨
  (b=29 ∧ d=10) ∨
  (b=29 ∧ d=11) ∨
  (b=30 ∧ d=9) ∨
  (b=31 ∧ d=9) ∨
  (b=32 ∧ d=9) ∨
  (b=33 ∧ d=9) ∨
  (b=33 ∧ d=10) ∨
  (b=34 ∧ d=9) ∨
  (b=34 ∧ d=10) ∨
  (b=35 ∧ d=9) ∨
  (b=35 ∧ d=10) ∨
  (b=36 ∧ d=9) ∨
  (b=36 ∧ d=10) ∨
  (b=37 ∧ d=9) ∨
  (b=37 ∧ d=10) ∨
  (b=38 ∧ d=9) ∨
  (b=38 ∧ d=10) ∨
  (b=39 ∧ d=9) ∨
  (b=40 ∧ d=9) ∨
  (b=41 ∧ d=9) ∨
  (b=42 ∧ d=9) ∨
  (b=43 ∧ d=9) ∨
  (b=43 ∧ d=10) ∨
  (b=44 ∧ d=9) ∨
  (b=44 ∧ d=10) ∨
  (b=45 ∧ d=10)
instance dec28 (b d:Nat):Decidable (list28 b d):=by unfold list28;infer_instance

theorem run28:Bare55.search157 28
    (fun b d=>exclude160 28 b d || decide (list28 b d))=true:=by decide +kernel
#print axioms run28

theorem colour28x28x618:arbitraryColourPlanHit2135 28 28 618:=by
  apply colour160 (d:=9) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour28x29x621:arbitraryColourPlanHit2135 28 29 621:=by
  apply colour160 (d:=11) (w:=6) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour28x34x756:arbitraryColourPlanHit2135 28 34 756:=by
  apply colour160 (d:=10) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour28x37x843:arbitraryColourPlanHit2135 28 37 843:=by
  apply colour160 (d:=9) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact28x43x982 (st:Strict 28 43 982):GridSpan 28 43 982 (expected 28 43 982):=by
  apply exact75 (j:=8) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour28x44x1008:arbitraryColourPlanHit2135 28 44 1008:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
