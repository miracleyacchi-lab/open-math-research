import FourPressureReduced
import Odd5_4_11_25Grid

namespace RectangularH3.Four

theorem four_pressure_first : GridSpan 4 11 25 (expected 4 11 25) := by
  have h : expected 4 11 25=29 := by decide
  rw [h]
  exact Packed5.Odd5_4_11_25.grid

theorem four_second_last_two {b c : ℕ}
    (h : Strict 4 b c) (hE : deficit 4 b c=L 4 b+2)
    (hLast : (b,c)≠(25,66) ∧ (b,c)≠(27,72)) :
    GridSpan 4 b c (expected 4 b c) :=
  four_second_except_last_two four_pressure_first h hE hLast

#print axioms four_pressure_first
#print axioms four_second_last_two
end RectangularH3.Four
