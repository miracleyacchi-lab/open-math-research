import BinaryThroughSeven
import BinaryScope4_8
import BinaryScope5_8
import BinaryScope6_8
import BinaryScope7_8
namespace RectangularH3
theorem grid_through_eight_seven_rows (a b c : Nat) (h : Strict a b c)
    (ha : a ≤ 7) (hb : b ≤ 8) :
    GridSpan a b c (expected a b c) := by
  by_cases hx : b ≤ 7
  · exact grid_through_seven a b c h hx
  have hb' : b = 8 := by omega
  subst b
  have h₁ := h.first
  rcases (show a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 by omega) with rfl|rfl|rfl|rfl
  · exact Binary.all_grid_4_8 h
  · exact Binary.all_grid_5_8 h
  · exact Binary.all_grid_6_8 h
  · exact Binary.all_grid_7_8 h
#print axioms grid_through_eight_seven_rows
end RectangularH3
