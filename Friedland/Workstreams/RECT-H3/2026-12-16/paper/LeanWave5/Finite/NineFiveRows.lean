import BinaryThroughEight
import BinaryScope4_9
import BinaryScope5_9
namespace RectangularH3
theorem grid_through_nine_five_rows (a b c : Nat) (h : Strict a b c)
    (hb : b ≤ 9) (hlim : b = 9 → a ≤ 5) :
    GridSpan a b c (expected a b c) := by
  by_cases hx : b ≤ 8
  · exact grid_through_eight a b c h hx
  have hb' : b = 9 := by omega
  have ha := hlim hb'
  have ha' := h.first
  subst b
  rcases (show a = 4 ∨ a = 5 by omega) with rfl|rfl
  · exact Binary.all_grid_4_9 h
  · exact Binary.all_grid_5_9 h
#print axioms grid_through_nine_five_rows
end RectangularH3
