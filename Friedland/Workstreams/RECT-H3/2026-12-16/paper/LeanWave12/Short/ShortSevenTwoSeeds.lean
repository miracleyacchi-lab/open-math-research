import ShortSevenGate
import Short456
import ShortSeed7_11_12FinalCached
import ShortSeed7_11_14FinalCached
import ShortSeed7_12_14FinalCached

namespace RectangularH3.G59

theorem short_seven_after_matching (matching : SevenMatchingRoute)
    (s39_40 : GridSpan 7 39 40 130) (s70_72 : GridSpan 7 70 72 240)
    {b c : Nat} (h : Strict 7 b c) (hc : c≤L 7 b) :
    GridSpan 7 b c (expected 7 b c) :=
  short_seven_of_matching_and_five matching
    QuotientBinary.seed_7_11_12 QuotientBinary.seed_7_11_14 QuotientBinary.seed_7_12_14
    s39_40 s70_72 h hc

theorem short_first_le_seven_after_matching (matching : SevenMatchingRoute)
    (s39_40 : GridSpan 7 39 40 130) (s70_72 : GridSpan 7 70 72 240)
    {a b c : Nat} (h : Strict a b c) (ha : a≤7) (hc : c≤L a b) :
    GridSpan a b c (expected a b c) := by
  by_cases h7 : a=7
  · subst a
    exact short_seven_after_matching matching s39_40 s70_72 h hc
  · exact short_grid_first_le_six h (by omega) hc

#print axioms short_first_le_seven_after_matching
end RectangularH3.G59
