import PencilOddGate2320
import Plateau

namespace RectangularH3.Backwards107
open ShortPencil.Wide

theorem early_odd_five_boundary_old_hit0225 {m : ℕ} (hm : 2≤m) :
    OddGate2320 5 (2*m+4) (2*m+1) (expected 5 (2*m+1) (2*m+4)) := by
  have hr : expected 5 (2*m+1) (2*m+4)=5*m+3 := by
    unfold expected
    rw [show 5+(2*m+1)+(2*m+4)-2=2*(2*m+4) by omega,
      ceil_eq_iff (by omega : 0<2*(2*m+4)) (by omega : 0<5*m+3)]
    constructor
    · calc
        _ = (2*m+4)*(2*((5*m+3)-1)) := by ring
        _ < (2*m+4)*(5*(2*m+1)) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = _ := by ring
    · calc
        _ = (2*m+4)*(5*(2*m+1)) := by ring
        _ ≤ (2*m+4)*(2*(5*m+3)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  rw [hr]
  refine ⟨by omega,by omega,5,3,by decide,by decide,by decide,?_,?_,by decide,?_⟩
  · omega
  · unfold L
    omega
  · omega

#print axioms early_odd_five_boundary_old_hit0225
end RectangularH3.Backwards107
