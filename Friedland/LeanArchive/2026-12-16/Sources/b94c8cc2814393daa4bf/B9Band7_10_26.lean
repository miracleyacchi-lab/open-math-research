import B9Band7_10_20
import B9Band7_21_26
namespace RectangularH3.Binary
theorem grid_band_7_9_10_26 {c : Nat} (h : Strict 7 9 c) (hl : 10 ≤ c) (hr : c ≤ 26) :
    GridSpan 7 9 c (expected 7 9 c) := by
  by_cases hc : c ≤ 20
  · exact grid_band_7_9_10_20 h hl hc
  · exact grid_band_7_9_21_26 h (by omega) hr
#print axioms grid_band_7_9_10_26
end RectangularH3.Binary
