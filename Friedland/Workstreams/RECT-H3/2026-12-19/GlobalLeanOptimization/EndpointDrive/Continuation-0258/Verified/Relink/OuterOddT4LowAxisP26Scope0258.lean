import LowerOddBoundaryCutP250225
import OuterOddT4LowAxisExact0258

namespace RectangularH3.Backwards107

theorem early_four_p26_odd_low_bound0258 {a b c : ℕ}
    (hs : Strict a b c) (ha : 9≤a) (hc : c=L a b+4)
    (hoa : a%2=1) (hob : b%2=1) (hp : scopeAfterLowerOddBoundary0225 a b c) :
    b≤2*(a*a)-a := by
  by_contra! hb
  have hP3 : scopeAfterPureNumericRoster1858 a b c :=
    hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact hP3.2.2 (odd_t4_max_low_axis_roster0258 ha hs.ordered₁ hb hc hoa hob)

#print axioms early_four_p26_odd_low_bound0258
end RectangularH3.Backwards107
