import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list33 (b d:Nat):Prop:=
  (b=33 ∧ d=10) ∨
  (b=38 ∧ d=10) ∨
  (b=39 ∧ d=10) ∨
  (b=40 ∧ d=9) ∨
  (b=40 ∧ d=10) ∨
  (b=41 ∧ d=10) ∨
  (b=42 ∧ d=10) ∨
  (b=48 ∧ d=10) ∨
  (b=49 ∧ d=10) ∨
  (b=50 ∧ d=10) ∨
  (b=51 ∧ d=10)
instance dec33 (b d:Nat):Decidable (list33 b d):=by unfold list33;infer_instance

theorem run33:Bare55.search157 33
    (fun b d=>exclude160 33 b d || decide (list33 b d))=true:=by decide +kernel
#print axioms run33

theorem colour33x39x1056:arbitraryColourPlanHit2135 33 39 1056:=by
  apply colour160 (d:=10) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour33x49x1357:arbitraryColourPlanHit2135 33 49 1357:=by
  apply colour160 (d:=10) (w:=9) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
