import HigherWideSqrtScope1828Thin1419

namespace RectangularH3.Backwards107

theorem valid_higher_wide_sqrt_1828 :
    ∀ {a b c : ℕ}, Strict a b c → higherWideSqrtHit1828 a b c →
      GridSpan a b c (expected a b c) :=
  fun hs hh => higher_wide_sqrt_hit_grid1828 hs hh

#print axioms valid_higher_wide_sqrt_1828
end RectangularH3.Backwards107
