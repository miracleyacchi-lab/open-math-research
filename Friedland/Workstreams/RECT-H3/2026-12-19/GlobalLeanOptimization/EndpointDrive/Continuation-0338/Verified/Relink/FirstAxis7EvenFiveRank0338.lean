import Plateau
import Mathlib.Tactic.Linarith
namespace RectangularH3
open scoped Nat

theorem expected_seven_even_five0338 {m : ℕ} (hm : 41≤m) :
    expected 7 (2*m) (2*m+10)=7*m+9 := by
  unfold expected
  rw [show 7+2*m+(2*m+10)-2=4*m+15 by omega]
  apply (ceil_eq_iff (show 0<4*m+15 by omega) (show 0<7*m+9 by omega)).mpr
  rw [show 7*m+9-1=7*m+8 by omega]
  constructor <;> nlinarith only [hm]

theorem seven_even_five_strict0338 {m : ℕ} (hm : 41≤m) :
    Strict 7 (2*m) (2*m+10) := by
  refine ⟨by decide,by omega,by omega,?_⟩
  unfold Upper
  omega

#print axioms expected_seven_even_five0338
#print axioms seven_even_five_strict0338
end RectangularH3
