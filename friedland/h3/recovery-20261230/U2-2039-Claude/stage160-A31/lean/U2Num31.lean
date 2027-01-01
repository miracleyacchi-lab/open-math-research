import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list31 (b d:Nat):Prop:=
  (b=31 ∧ d=9) ∨
  (b=31 ∧ d=10) ∨
  (b=32 ∧ d=9) ∨
  (b=32 ∧ d=10) ∨
  (b=33 ∧ d=9) ∨
  (b=33 ∧ d=10) ∨
  (b=34 ∧ d=10) ∨
  (b=35 ∧ d=10) ∨
  (b=39 ∧ d=9) ∨
  (b=40 ∧ d=9) ∨
  (b=40 ∧ d=10) ∨
  (b=41 ∧ d=9) ∨
  (b=41 ∧ d=10) ∨
  (b=42 ∧ d=9) ∨
  (b=42 ∧ d=10) ∨
  (b=43 ∧ d=10) ∨
  (b=44 ∧ d=10) ∨
  (b=50 ∧ d=10) ∨
  (b=51 ∧ d=10)
instance dec31 (b d:Nat):Decidable (list31 b d):=by unfold list31;infer_instance

theorem run31:Bare55.search157 31
    (fun b d=>exclude160 31 b d || decide (list31 b d))=true:=by decide +kernel
#print axioms run31

theorem colour31x31x763:arbitraryColourPlanHit2135 31 31 763:=by
  apply colour160 (d:=10) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour31x41x1042:arbitraryColourPlanHit2135 31 41 1042:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact31x50x1296 (st:Strict 31 50 1296):GridSpan 31 50 1296 (expected 31 50 1296):=by
  apply exact75 (j:=9) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem exact31x51x1325 (st:Strict 31 51 1325):GridSpan 31 51 1325 (expected 31 51 1325):=by
  apply exact75 (j:=10) (t:=1) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

end
end RectangularH3.U2Jan
