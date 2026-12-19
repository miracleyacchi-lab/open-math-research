import CoreFanTerminalCritical478

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped Nat
noncomputable section

/-- Terminal coefficient vanishing at the strict problem's literal
expected rank, simultaneously for every prefix of the stated length. -/
theorem actual_terminal_expected479 {a b c : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : Strict a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=expected a b c) e≠0) :
    Generic (fun x : Arm293 a b c (expected a b c) ⊕ J → ℂ =>
      ∀ U : Finset (Fin (expected a b c)),
        U.card=deficit a b c ⌈/⌉ (b-1) →
        actualCoefficient460 Sum.inl (fanRawWord307 e) x U=⊥) := by
  have ha := s.first
  have hab := s.ordered₁
  exact actual_terminal_automatic477 e hD (by omega) (terminal_critical_rank_ge_axis478 s)

#print axioms actual_terminal_expected479
end
end RectangularH3.FortyEight.SmallWide
