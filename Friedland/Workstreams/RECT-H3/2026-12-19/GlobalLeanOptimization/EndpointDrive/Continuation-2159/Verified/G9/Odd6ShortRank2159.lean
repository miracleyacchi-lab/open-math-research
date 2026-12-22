import Plateau
import Mathlib.Tactic.Linarith
namespace RectangularH3
open scoped Nat
theorem expected_6_odd_short_shift2159 {m : ℕ} (hm : 5 ≤ m) :
    expected 6 (2*m+1) (2*m+6) = 6*m+5 := by
  unfold expected
  rw [show 6+(2*m+1)+(2*m+6)-2 = 4*m+11 by omega]
  apply (ceil_eq_iff (by omega) (by omega)).2
  rw [show 6*m+5-1=6*m+4 by omega]
  constructor <;> nlinarith
#print axioms expected_6_odd_short_shift2159
end RectangularH3
