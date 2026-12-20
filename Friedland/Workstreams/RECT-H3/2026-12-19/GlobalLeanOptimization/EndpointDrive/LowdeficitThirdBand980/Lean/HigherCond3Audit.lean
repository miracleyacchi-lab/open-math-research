import Mathlib.Tactic.Linarith

namespace RectangularH3.HigherCond3Audit

/-- HIGHER §2(3) after denominator clearing. This rearrangement uses integer
subtraction throughout; to check it over naturals, use the RHS, with W=a+k-3
and a+k≥3. The geometric application still requires the original f≥L guard. -/
theorem signed_iff_additive (L f D W : ℤ) :
    f * D * L - L ^ 3 ≥ W * (f ^ 2 - L ^ 2) ↔
      L ^ 3 + W * f ^ 2 ≤ f * D * L + W * L ^ 2 := by
  rw [mul_sub]
  constructor <;> intro h <;> linarith only [h]

/-- Forcing the square-root choice at this example gives the wrong reserve,
but the actual branch uses k=7. These are exact arithmetic statements only. -/
theorem example_guard_and_room :
    (437 : ℕ) ≤ 12342 ∧ 2 * 350 < 1050 ∧ 1050 ≤ 3 * 350 ∧
    350 < 4 * 88 ∧ ¬ (4 * 1050 < 5 * 436) ∧
    max 7 (4 + (4-1) * (7-4)) = (13 : ℕ) ∧
    13 < 88 ∧ 85 ≥ 7 ∧ (88-13) * 85 ≥ (88-1) * 7 ∧
    ¬ (106 < 88) := by
  decide

end RectangularH3.HigherCond3Audit

#print axioms RectangularH3.HigherCond3Audit.signed_iff_additive
#print axioms RectangularH3.HigherCond3Audit.example_guard_and_room
