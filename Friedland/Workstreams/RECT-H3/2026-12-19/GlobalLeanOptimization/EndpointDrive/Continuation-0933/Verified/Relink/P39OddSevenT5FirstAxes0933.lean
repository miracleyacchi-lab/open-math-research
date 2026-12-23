import Five812CutP380853
import OddSevenT5FirstAxes0853

namespace RectangularH3.Backwards107

/-- Actual P37 consumption of the old all-width odd t=5 theorem.
The whole non-small-deficit a=7 odd branch on this diagonal is empty. -/
theorem p39_no_odd_seven_t5_first_axes0933 {b c : ℕ}
    (hs : Strict 7 b c) (ho : b%2=1)
    (hc : c=L 7 b+5) (he : 3*b<deficit 7 b c)
    (hp : scopeAfterFive8120853 7 b c) : False := by
  have hp31 : scopeAfterOddFiveBottom0411 7 b c := hp.1.1.1.1.1.1.1.1
  exact p31_no_odd_seven_t5_first_axes0853 hs ho hc he hp31

#print axioms p39_no_odd_seven_t5_first_axes0933
end RectangularH3.Backwards107
