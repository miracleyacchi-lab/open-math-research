import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list32 (b d:Nat):Prop:=
  (b=32 ∧ d=9) ∨
  (b=32 ∧ d=10) ∨
  (b=33 ∧ d=10) ∨
  (b=34 ∧ d=10) ∨
  (b=39 ∧ d=10) ∨
  (b=40 ∧ d=9) ∨
  (b=40 ∧ d=10) ∨
  (b=41 ∧ d=9) ∨
  (b=41 ∧ d=10) ∨
  (b=42 ∧ d=10) ∨
  (b=43 ∧ d=10) ∨
  (b=49 ∧ d=10) ∨
  (b=50 ∧ d=10) ∨
  (b=51 ∧ d=10)
instance dec32 (b d:Nat):Decidable (list32 b d):=by unfold list32;infer_instance

theorem run32:Bare55.search157 32
    (fun b d=>exclude160 32 b d || decide (list32 b d))=true:=by decide +kernel
#print axioms run32

theorem colour32x40x1050:arbitraryColourPlanHit2135 32 40 1050:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact32x49x1312 (st:Strict 32 49 1312):GridSpan 32 49 1312 (expected 32 49 1312):=by
  apply exact75 (j:=9) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour32x50x1342:arbitraryColourPlanHit2135 32 50 1342:=by
  apply colour160 (d:=10) (w:=9) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact32x51x1371 (st:Strict 32 51 1371):GridSpan 32 51 1371 (expected 32 51 1371):=by
  apply exact75 (j:=10) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

end
end RectangularH3.U2Jan
