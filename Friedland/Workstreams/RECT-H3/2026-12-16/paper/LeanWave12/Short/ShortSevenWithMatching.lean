import MatchingSliceGlue
import ShortSevenTwoSeeds

namespace RectangularH3.G59

theorem seven_matching_route : SevenMatchingRoute := by
  intro b c r hb hc hs ht
  exact Boundary.Matching.matching_grid (a:=7) (b:=b) (c:=c) (r:=r) (t:=3)
    (by decide) hb hc hs ht

/-- All strict short-third H3 formats with first axis at most seven,
except for the need for these two specifically named perfect seed witnesses. -/
theorem short_first_le_seven_of_two_perfect_seeds
    (s39_40 : GridSpan 7 39 40 130) (s70_72 : GridSpan 7 70 72 240)
    {a b c : Nat} (h : Strict a b c) (ha : a≤7) (hc : c≤L a b) :
    GridSpan a b c (expected a b c) :=
  short_first_le_seven_after_matching seven_matching_route s39_40 s70_72 h ha hc

theorem short_seven_of_two_perfect_seeds
    (s39_40 : GridSpan 7 39 40 130) (s70_72 : GridSpan 7 70 72 240)
    {b c : Nat} (h : Strict 7 b c) (hc : c≤L 7 b) :
    GridSpan 7 b c (expected 7 b c) :=
  short_first_le_seven_of_two_perfect_seeds s39_40 s70_72 h (by decide) hc

#print axioms short_first_le_seven_of_two_perfect_seeds
end RectangularH3.G59
