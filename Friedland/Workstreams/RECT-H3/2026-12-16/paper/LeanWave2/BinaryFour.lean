import BinaryScope4_4
import BinaryScope4_5
import BinaryScope4_6

/-!
# First eighteen genuine H3 formats

There are twelve critical plateau endpoints, not eighteen independent
rank checks. All three lower-width rows are unconditional.
-/

namespace RectangularH3

theorem grid_four_through_six (b c : Nat) (h : Strict 4 b c) (hb : b ≤ 6) :
    GridSpan 4 b c (expected 4 b c) := by
  have ha := h.ordered₁
  rcases (show b = 4 ∨ b = 5 ∨ b = 6 by omega) with rfl | rfl | rfl
  · exact Binary.all_grid_4_4 h
  · exact Binary.all_grid_4_5 h
  · exact Binary.all_grid_4_6 h

theorem span_four_through_six (b c : Nat) (h : Strict 4 b c) (hb : b ≤ 6) :
    SpanAt 4 b c := by
  obtain ⟨x,y,z,hw⟩ := grid_four_through_six b c h hb
  exact ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, hw⟩

#print axioms grid_four_through_six
#print axioms span_four_through_six

end RectangularH3
