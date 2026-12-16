import GlobalEasyG59
import ShortPlateau
namespace RectangularH3.G59
open scoped Nat

/-- The easy budget gives an actual critical-preserving width step
whenever the ceiling plateau does not jump. -/
theorem easy_plateau_step {a b u : ℕ} (hu : u+2<a) (hab : a≤b)
    (hb : b+(b+u) ≤ 2*(2*expected a b (b+u)/a)+(a-2))
    (hstep : expected a (b+2) (b+2+u) = expected a b (b+u)+a)
    (h : SpanAt a b (b+u)) :
    GridSpan a (b+2) (b+2+u) (expected a (b+2) (b+2+u)) := by
  apply grid_of_complex
  rw [hstep,show b+2+u = b+u+2 by omega]
  exact easy_width_two (by omega) (by omega) (by omega) hb h
#print axioms easy_plateau_step
end RectangularH3.G59
