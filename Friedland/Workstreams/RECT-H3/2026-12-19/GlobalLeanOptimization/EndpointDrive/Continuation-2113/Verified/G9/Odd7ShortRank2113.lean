import Plateau
import Mathlib.Tactic.Linarith
namespace RectangularH3
open scoped Nat
theorem expected_7_odd_short_shift2113 {m : ℕ} (hm : 17 ≤ m) :
    expected 7 (2*m+1) (2*m+7) = 7*m+6 := by
  unfold expected
  rw [show 7+(2*m+1)+(2*m+7)-2 = 4*m+13 by omega]
  apply (ceil_eq_iff (by omega) (by omega)).2
  rw [show 7*m+6-1=7*m+5 by omega]
  constructor <;> nlinarith
#print axioms expected_7_odd_short_shift2113
end RectangularH3
