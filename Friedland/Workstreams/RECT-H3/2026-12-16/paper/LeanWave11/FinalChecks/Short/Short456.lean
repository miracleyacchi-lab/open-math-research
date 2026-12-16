import ShortFourFive
import ShortFiveSix

namespace RectangularH3.G59

/-- The contiguous interval of first axes 4, 5 and 6, with all widths and all
strict H3 instances on the short third-axis side (including the diagonal). -/
theorem short_grid_first_le_six {a b c : Nat} (h : Strict a b c) (ha : a≤6)
    (hc : c≤L a b) : GridSpan a b c (expected a b c) := by
  by_cases h4 : a=4
  · subst a
    exact short_four h hc
  have hmin := h.first
  exact short_five_six h (by omega) hc

#print axioms short_grid_first_le_six

end RectangularH3.G59
