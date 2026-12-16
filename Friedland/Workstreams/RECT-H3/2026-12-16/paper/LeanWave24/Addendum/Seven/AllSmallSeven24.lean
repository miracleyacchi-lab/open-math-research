import ShortSevenOutside
import Seven39Orbit
import OrbitGrid7_70_72

namespace RectangularH3.SubmissionWave24
theorem all_short_four_to_seven {a b c : Nat} (h : Strict a b c) (ha : a≤7) (hc : c≤L a b) :
    GridSpan a b c (expected a b c) :=
  G59.short_first_le_seven_of_two_perfect_seeds Seven39Orbit.seven_39_40_orbit
    CyclicMultiBlock24.grid_7_70_72 h ha hc
#print axioms all_short_four_to_seven
end RectangularH3.SubmissionWave24
