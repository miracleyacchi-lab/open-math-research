import BinaryEightSevenRows
import ShallowEight
import LargeEightPlateau
import NodalPlateau
namespace RectangularH3
theorem grid_near_eight (a b c : Nat) (h : Strict a b c) (hb : b ≤ 8)
    (hp : a = 8 → 20 ≤ c → c ≤ 38 → False) :
    GridSpan a b c (expected a b c) := by
  by_cases ha : a ≤ 7
  · exact grid_through_eight_seven_rows a b c h ha hb
  have hab := h.ordered₁
  have ea : a = 8 := by omega
  have eb : b = 8 := by omega
  subst a
  subst b
  by_cases hc : c ≤ 19
  · exact Binary.shallow_eight_grid h hc
  by_cases hm : 39 ≤ c ∧ c ≤ 42
  · exact Binary.large_eight_grid hm.1 hm.2
  have ht : 42 < c := by
    by_contra hx
    have hlt : c ≤ 38 := by omega
    exact hp rfl (by omega) hlt
  have hupper : c < 49 := h.upper
  apply Nodal.penultimate_grid h
  rcases (show c = 43 ∨ c = 44 ∨ c = 45 ∨ c = 46 ∨ c = 47 ∨ c = 48 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide
#print axioms grid_near_eight
end RectangularH3
