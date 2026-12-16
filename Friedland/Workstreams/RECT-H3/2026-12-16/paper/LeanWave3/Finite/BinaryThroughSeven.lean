import BinarySmall
import BinaryScope4_7
import BinaryScope5_7
import BinaryScope6_7
import BinaryScope7_7
namespace RectangularH3

theorem grid_through_seven (a b c : Nat) (h : Strict a b c) (hb : b ≤ 7) :
    GridSpan a b c (expected a b c) := by
  by_cases hx : b ≤ 6
  · exact grid_through_six a b c h hx
  have hb' : b = 7 := by omega
  subst b
  have h₁ := h.first
  have h₂ := h.ordered₁
  rcases (show a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 by omega) with rfl|rfl|rfl|rfl
  · exact Binary.all_grid_4_7 h
  · exact Binary.all_grid_5_7 h
  · exact Binary.all_grid_6_7 h
  · exact Binary.all_grid_7_7 h

#print axioms grid_through_seven
end RectangularH3
