import Plateau
import Mathlib.Tactic.Linarith

namespace RectangularH3
open scoped Nat
theorem expected_7_even_short_shift2033 {m : ℕ} (hm : 5 ≤ m) :
    expected 7 (2*m) (2*m+6) = 7*m+2 := by
  unfold expected
  rw [show 7+2*m+(2*m+6)-2 = 4*m+11 by omega]
  apply (ceil_eq_iff (by omega) (by omega)).2
  rw [show 7*m+2-1=7*m+1 by omega]
  constructor <;> nlinarith
#print axioms expected_7_even_short_shift2033
end RectangularH3
