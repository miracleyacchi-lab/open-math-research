import BinaryFour
import BinaryScope5_5
import BinaryScope5_6
import BinaryScope6_6

/-! # Every strictly admissible format with second dimension at most six -/

namespace RectangularH3

theorem grid_through_six (a b c : Nat) (h : Strict a b c) (hb : b ≤ 6) :
    GridSpan a b c (expected a b c) := by
  have h₁ := h.first
  have h₂ := h.ordered₁
  rcases (show a = 4 ∨ a = 5 ∨ a = 6 by omega) with rfl | rfl | rfl
  · exact grid_four_through_six b c h hb
  · rcases (show b = 5 ∨ b = 6 by omega) with rfl | rfl
    · exact Binary.all_grid_5_5 h
    · exact Binary.all_grid_5_6 h
  · have : b = 6 := by omega
    subst b
    exact Binary.all_grid_6_6 h

theorem span_through_six (a b c : Nat) (h : Strict a b c) (hb : b ≤ 6) :
    SpanAt a b c := by
  obtain ⟨x,y,z,hw⟩ := grid_through_six a b c h hb
  exact ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, hw⟩

#print axioms grid_through_six
#print axioms span_through_six

end RectangularH3
