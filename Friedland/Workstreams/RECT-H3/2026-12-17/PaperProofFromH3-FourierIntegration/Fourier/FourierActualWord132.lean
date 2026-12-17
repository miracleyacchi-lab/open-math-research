import FourierStationaryClose131
import ActualPairOpen132

/-! The rect-H3 defect actually produces a moving first direction,
using the now-unconditional stationary Fourier code-open. -/
namespace RectangularH3.FortyEight.Mixed

theorem long_strict_actual_first_word132 {a b c : ℕ}
    (ha : 10 ≤ a) (h : Strict a b c) (hc : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c)) :
    ActualFirstWord132 (expected a b c) a b c :=
  strict_actual_first_word132 h hfail (stationary_fourier_code_open131 ha h hc)

#print axioms long_strict_actual_first_word132
end RectangularH3.FortyEight.Mixed
