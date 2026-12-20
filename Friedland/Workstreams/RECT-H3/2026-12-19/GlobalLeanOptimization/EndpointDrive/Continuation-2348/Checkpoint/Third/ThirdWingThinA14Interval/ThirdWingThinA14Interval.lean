import ThirdWingThinA14Part00
import ThirdWingThinA14Part01
import ThirdWingThinA14Part02
import ThirdWingThinA14Part03
import ThirdWingThinA14Part04
import Mathlib.Tactic.IntervalCases
namespace RectangularH3.EarlyTransport46
theorem wing_thin_14_interval {b : ℕ} (hl : 52≤b) (hu : b≤64) :
    GridSpan 14 b (14+b+1) (expected 14 b (14+b+1)) := by
  interval_cases b
  · exact wing_thin_14_52_actual
  · exact wing_thin_14_53_actual
  · exact wing_thin_14_54_actual
  · exact wing_thin_14_55_actual
  · exact wing_thin_14_56_actual
  · exact wing_thin_14_57_actual
  · exact wing_thin_14_58_actual
  · exact wing_thin_14_59_actual
  · exact wing_thin_14_60_actual
  · exact wing_thin_14_61_actual
  · exact wing_thin_14_62_actual
  · exact wing_thin_14_63_actual
  · exact wing_thin_14_64_actual
#print axioms wing_thin_14_interval
end RectangularH3.EarlyTransport46
