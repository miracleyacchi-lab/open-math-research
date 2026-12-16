import BinaryThroughSeven
import BoundaryPlateau
import BinaryScope4_8
import BinaryScope5_8
import BinaryScope6_8
import BinaryScope7_8
import BinaryScope8_8
namespace RectangularH3
theorem grid_through_eight (a b c : Nat) (h : Strict a b c) (hb : b ≤ 8) :
    GridSpan a b c (expected a b c) := by
  by_cases hx : b ≤ 7
  · exact grid_through_seven a b c h hx
  have hb' : b = 8 := by omega
  subst b
  have h₁ := h.first
  have h₂ := h.ordered₁
  rcases (show a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact Binary.all_grid_4_8 h
  · exact Binary.all_grid_5_8 h
  · exact Binary.all_grid_6_8 h
  · exact Binary.all_grid_7_8 h
  · exact Binary.all_grid_8_8 h
theorem inclusive_grid_through_eight {a b c : Nat} (h : Inclusive a b c) (hb : b ≤ 8) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases h with hs | hc
  · exact grid_through_eight a b c hs hb
  · exact Boundary.boundary_grid h.first h.ordered₁ hc
#print axioms grid_through_eight
#print axioms inclusive_grid_through_eight
end RectangularH3
