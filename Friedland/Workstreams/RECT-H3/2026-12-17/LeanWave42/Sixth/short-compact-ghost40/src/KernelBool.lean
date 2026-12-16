import Lean.Elab.Tactic.Basic

open Lean Lean.Elab.Tactic

/-!
This tactic assigns the literal proof `Eq.refl Bool.true` without
doing an additional pre-kernel definitional-equality check. The Lean
kernel still checks every emitted theorem statement. If the Boolean
does not reduce to true, the declaration is rejected.
-/
elab "kernel_bool_refl" : tactic => do
  let g ← getMainGoal
  g.assign (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true))
  replaceMainGoal []

theorem trueTest : (1+2 == 3) = true := by kernel_bool_refl
#print axioms trueTest
