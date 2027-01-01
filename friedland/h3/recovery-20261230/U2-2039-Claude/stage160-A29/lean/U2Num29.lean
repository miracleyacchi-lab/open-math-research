import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list29 (b d:Nat):Prop:=
  (b=29 ∧ d=9) ∨
  (b=30 ∧ d=9) ∨
  (b=31 ∧ d=9) ∨
  (b=32 ∧ d=9) ∨
  (b=32 ∧ d=10) ∨
  (b=33 ∧ d=9) ∨
  (b=33 ∧ d=10) ∨
  (b=34 ∧ d=9) ∨
  (b=34 ∧ d=10) ∨
  (b=35 ∧ d=9) ∨
  (b=35 ∧ d=10) ∨
  (b=36 ∧ d=10) ∨
  (b=37 ∧ d=9) ∨
  (b=37 ∧ d=10) ∨
  (b=38 ∧ d=9) ∨
  (b=39 ∧ d=9) ∨
  (b=40 ∧ d=9) ∨
  (b=41 ∧ d=9) ∨
  (b=42 ∧ d=9) ∨
  (b=42 ∧ d=10) ∨
  (b=43 ∧ d=9) ∨
  (b=43 ∧ d=10) ∨
  (b=44 ∧ d=9) ∨
  (b=44 ∧ d=10) ∨
  (b=45 ∧ d=10) ∨
  (b=46 ∧ d=10)
instance dec29 (b d:Nat):Decidable (list29 b d):=by unfold list29;infer_instance

theorem run29:Bare55.search157 29
    (fun b d=>exclude160 29 b d || decide (list29 b d))=true:=by decide +kernel
#print axioms run29

theorem colour29x33x760:arbitraryColourPlanHit2135 29 33 760:=by
  apply colour160 (d:=10) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact29x42x994 (st:Strict 29 42 994):GridSpan 29 42 994 (expected 29 42 994):=by
  apply exact75 (j:=8) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour29x43x1021:arbitraryColourPlanHit2135 29 43 1021:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
