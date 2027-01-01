import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list35 (b d:Nat):Prop:=
  (b=36 ∧ d=10) ∨
  (b=37 ∧ d=10) ∨
  (b=38 ∧ d=9) ∨
  (b=38 ∧ d=10) ∨
  (b=39 ∧ d=10) ∨
  (b=40 ∧ d=10) ∨
  (b=46 ∧ d=10) ∨
  (b=47 ∧ d=10) ∨
  (b=48 ∧ d=10) ∨
  (b=49 ∧ d=10)
instance dec35 (b d:Nat):Decidable (list35 b d):=by unfold list35;infer_instance

theorem run35:Bare55.search157 35
    (fun b d=>exclude160 35 b d || decide (list35 b d))=true:=by decide +kernel
#print axioms run35

theorem exact35x36x1031 (st:Strict 35 36 1031):GridSpan 35 36 1031 (expected 35 36 1031):=by
  apply exact75 (j:=8) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour35x37x1063:arbitraryColourPlanHit2135 35 37 1063:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour35x47x1382:arbitraryColourPlanHit2135 35 47 1382:=by
  apply colour160 (d:=10) (w:=9) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
