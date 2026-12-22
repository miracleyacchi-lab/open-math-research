import OuterT4P26Project0225
import OuterT12P220013

namespace RectangularH3.Backwards107

/-- Only the positive part of the early OUTER diagonal. No new cut: every
    excluded point is certified by a true ancestor Hit of the real P26 scope. -/
theorem outer_positive_through_four_p26_0225 {a b c : Nat}
    (hs : Strict a b c) (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (h1 : L a b<c) (h4 : c≤L a b+4) : ¬scopeAfterLowerOddBoundary0225 a b c := by
  intro hp
  by_cases h3 : c≤L a b+3
  · exact outer_through_three_p22_0013 hs ha ha' hb h1 h3 hp.1.1.1.1
  · exact outer_t4_p26_empty0225 hs ha ha' hb (by omega) hp

#print axioms outer_positive_through_four_p26_0225
end RectangularH3.Backwards107
