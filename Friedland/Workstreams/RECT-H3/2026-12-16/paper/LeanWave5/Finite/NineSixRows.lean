import NineFiveRows
import BinaryScope6_9
namespace RectangularH3
theorem grid_through_nine_six_rows (a b c : Nat) (h : Strict a b c)
    (hb : b ≤ 9) (hlim : b = 9 → a ≤ 6) :
    GridSpan a b c (expected a b c) := by
  by_cases hx : b ≤ 8
  · exact grid_through_eight a b c h hx
  have hb' : b = 9 := by omega
  have ha := hlim hb'
  subst b
  rcases (show a ≤ 5 ∨ a = 6 by omega) with ha'|rfl
  · exact grid_through_nine_five_rows a 9 c h hb (fun _ => ha')
  · exact Binary.all_grid_6_9 h
#print axioms grid_through_nine_six_rows
end RectangularH3
