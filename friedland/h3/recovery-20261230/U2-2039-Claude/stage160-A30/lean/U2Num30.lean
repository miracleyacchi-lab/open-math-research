import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list30 (b d:Nat):Prop:=
  (b=30 ∧ d=9) ∨
  (b=31 ∧ d=9) ∨
  (b=31 ∧ d=10) ∨
  (b=32 ∧ d=9) ∨
  (b=32 ∧ d=10) ∨
  (b=33 ∧ d=9) ∨
  (b=33 ∧ d=10) ∨
  (b=34 ∧ d=9) ∨
  (b=34 ∧ d=10) ∨
  (b=35 ∧ d=10) ∨
  (b=36 ∧ d=10) ∨
  (b=38 ∧ d=9) ∨
  (b=39 ∧ d=9) ∨
  (b=40 ∧ d=9) ∨
  (b=41 ∧ d=9) ∨
  (b=41 ∧ d=10) ∨
  (b=42 ∧ d=9) ∨
  (b=42 ∧ d=10) ∨
  (b=43 ∧ d=9) ∨
  (b=43 ∧ d=10) ∨
  (b=44 ∧ d=10) ∨
  (b=45 ∧ d=10) ∨
  (b=46 ∧ d=10) ∨
  (b=51 ∧ d=10)
instance dec30 (b d:Nat):Decidable (list30 b d):=by unfold list30;infer_instance

theorem run30:Bare55.search157 30
    (fun b d=>exclude160 30 b d || decide (list30 b d))=true:=by decide +kernel
#print axioms run30

theorem colour30x32x762:arbitraryColourPlanHit2135 30 32 762:=by
  apply colour160 (d:=10) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour30x42x1032:arbitraryColourPlanHit2135 30 42 1032:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact30x51x1279 (st:Strict 30 51 1279):GridSpan 30 51 1279 (expected 30 51 1279):=by
  apply exact75 (j:=10) (t:=2) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

end
end RectangularH3.U2Jan
