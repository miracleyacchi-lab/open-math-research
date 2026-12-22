import Target
import SixOneDeficitNat

namespace RectangularH3.FirstAxes.SixOne
open scoped Nat

private theorem six_one_denominator (b c : ℕ) :
    6+b+c-2 = (b+4)+c := by omega

theorem literal_six_one_deficit_floor (b c : ℕ) :
    deficit 6 b c = (6*b)*(b+4)/((b+4)+c) := by
  have hd : 0 < (b+4)+c := by omega
  unfold deficit expected
  rw [six_one_denominator b c]
  exact actual_deficit_ceil_to_floor (6*b) (b+4) c hd

end RectangularH3.FirstAxes.SixOne
