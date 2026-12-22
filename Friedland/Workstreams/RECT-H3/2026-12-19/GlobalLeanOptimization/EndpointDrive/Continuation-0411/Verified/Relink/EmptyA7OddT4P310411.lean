import OddFiveCutP300411
import EmptyA7OddT4P300411

namespace RectangularH3.Backwards107

theorem no_odd_seven_t4_shape_p31_0411 {b c : ℕ}
    (hs : Strict 7 b c) (hb : b%2=1) (hc : c=b+9) :
    ¬ scopeAfterOddFiveBottom0411 7 b c :=
  fun h => no_odd_seven_t4_shape_p30_0411 hs hb hc h.1

#print axioms no_odd_seven_t4_shape_p31_0411
end RectangularH3.Backwards107
