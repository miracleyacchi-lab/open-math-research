import NineSixRows
import B9Scope7
import B9Scope8
import B9Scope9
import BoundaryPlateau
namespace RectangularH3

theorem grid_through_nine (a b c : Nat) (h : Strict a b c) (hb : b ≤ 9) :
    GridSpan a b c (expected a b c) := by
  by_cases hsmall : b ≤ 8
  · exact grid_through_eight a b c h hsmall
  have hb' : b = 9 := by omega
  subst b
  have h₁ := h.first
  have h₂ := h.ordered₁
  rcases (show a ≤ 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 by omega) with ha | rfl | rfl | rfl
  · exact grid_through_nine_six_rows a 9 c h (by decide) (fun _ => ha)
  · exact Binary.all_grid_7_9 h
  · exact Binary.all_grid_8_9 h
  · exact Binary.all_grid_9_9 h

theorem inclusive_grid_through_nine {a b c : Nat} (h : Inclusive a b c) (hb : b ≤ 9) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases h with hs | hc
  · exact grid_through_nine a b c hs hb
  · exact Boundary.boundary_grid h.first h.ordered₁ hc

#print axioms grid_through_nine
#print axioms inclusive_grid_through_nine
end RectangularH3
