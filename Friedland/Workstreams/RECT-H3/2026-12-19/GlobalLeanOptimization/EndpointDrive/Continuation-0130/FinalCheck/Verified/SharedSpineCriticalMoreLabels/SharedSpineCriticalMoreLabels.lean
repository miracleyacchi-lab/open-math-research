import Plateau

namespace RectangularH3.SharedSpine
open scoped Nat

/-- Every strict H3 input has enough labels to delete a specified outside
mark and retain a third-coordinate Vandermonde basis. -/
theorem critical_more_labels_than_third {a b c : ℕ}
    (ha : 4 ≤ a) (hb : a ≤ b) (hbc : b < c) (hu : c < (a-1)*(b-1)) :
    c < expected a b c := by
  have hsplit : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  have hprod : a+b+c-2 < a*b := by omega
  by_contra! hn
  unfold expected at hn
  have h := (_root_.ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mp hn
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hprod (by omega : 0<c))) h

#print axioms critical_more_labels_than_third
end RectangularH3.SharedSpine
