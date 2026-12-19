import CoreFanTerminalSymmetry475
import CoreFanTerminalBudgetCeil476

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped Nat
noncomputable section

theorem actual_terminal_automatic477 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0)
    (hb : 2≤b) (hr : a≤r) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      ∀ U : Finset (Fin r), U.card=(a*b-r) ⌈/⌉ (b-1) →
        actualCoefficient460 Sum.inl (fanRawWord307 e) x U=⊥) := by
  obtain ⟨ha,ht,hs⟩ := actual_terminal_budget_ceil476 hb hr
  exact actual_terminal_symmetry475 e hD (Fin.castLEEmb ht) (by omega) ha hs

#print axioms actual_terminal_automatic477
end
end RectangularH3.FortyEight.SmallWide
