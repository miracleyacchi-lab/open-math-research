import Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3
open scoped Nat

theorem expected_odd_five_short2253 {m : ℕ} (hm : 4≤m) :
    expected 5 (2*m+1) (2*m+5)=5*m+4 := by
  unfold expected
  rw [show 5+(2*m+1)+(2*m+5)-2=4*m+9 by omega]
  apply (ceil_eq_iff (show 0<4*m+9 by omega) (show 0<5*m+4 by omega)).mpr
  rw [show 5*m+4-1=5*m+3 by omega]
  constructor <;> nlinarith only [hm]

#print axioms expected_odd_five_short2253
end RectangularH3
