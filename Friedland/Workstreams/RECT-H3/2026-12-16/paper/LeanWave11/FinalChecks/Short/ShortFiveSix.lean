import ShortSixConditional
import ShortSeed6_20_21FinalCached
import ShortSeed6_21_22FinalCached

namespace RectangularH3.G59
theorem short_five_six {a b c : ℕ} (h : Strict a b c) (ha : a=5 ∨ a=6)
    (hc : c≤L a b) : GridSpan a b c (expected a b c) :=
  short_five_six_of_two_seeds QuotientBinary.seed_6_20_21 QuotientBinary.seed_6_21_22 h ha hc

#print axioms short_five_six
end RectangularH3.G59
