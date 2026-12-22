import Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3
open scoped Nat

theorem expected_five_bottom_even0338 {m : ℕ} (hm : 5≤m) :
    expected 5 (2*m) (2*m+1)=5*m-2 := by
  unfold expected
  rw [show 5+2*m+(2*m+1)-2=4*m+4 by omega]
  apply (ceil_eq_iff (show 0<4*m+4 by omega) (show 0<5*m-2 by omega)).mpr
  rw [show 5*m-2-1=5*m-3 by omega]
  have h2 : 5*m-2+2=5*m := by omega
  have h3 : 5*m-3+3=5*m := by omega
  constructor
  · nlinarith only [hm,h3]
  · nlinarith only [hm,h2]

theorem expected_five_bottom_odd0338 {m : ℕ} (hm : 5≤m) :
    expected 5 (2*m+1) (2*m+2)=5*m+1 := by
  unfold expected
  rw [show 5+(2*m+1)+(2*m+2)-2=4*m+6 by omega]
  apply (ceil_eq_iff (show 0<4*m+6 by omega) (show 0<5*m+1 by omega)).mpr
  rw [show 5*m+1-1=5*m by omega]
  constructor <;> nlinarith only [hm]
#print axioms expected_five_bottom_even0338
#print axioms expected_five_bottom_odd0338
end RectangularH3
