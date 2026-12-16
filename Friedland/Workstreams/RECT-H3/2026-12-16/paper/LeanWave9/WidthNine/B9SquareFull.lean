import B9Mid_36_52
import B9TopNine
import B9Band9_10_27
import B9Band9_28_35
namespace RectangularH3

theorem grid_square_nine_last {c : Nat} (h : Strict 9 9 c) :
    GridSpan 9 9 c (expected 9 9 c) := by
  have hl := h.ordered₂
  by_cases hc : c ≤ 27
  · exact Binary.grid_band_9_9_10_27 h (by omega) hc
  by_cases hc' : c ≤ 35
  · exact Binary.grid_band_9_9_28_35 h (by omega) hc'
  by_cases hc'' : c ≤ 52
  · exact Binary.grid_band_9_9_36_52 (by omega) hc''
  exact Binary.grid_9_9_from53 h (by omega)

#print axioms grid_square_nine_last
end RectangularH3
