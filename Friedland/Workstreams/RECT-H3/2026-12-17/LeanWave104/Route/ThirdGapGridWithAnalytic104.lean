import ThirdRouteElimLiteral101
import ThirdFourGrid103
import ThirdDivisibleGrid104

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Glue the exact third-gap partition to the genuine original integer-grid
theorems. The small, canonical and finite leaves are explicit obligations. -/
theorem third_gap_grid_with_analytic104 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (analyticInput : 25≤a → 6*a≤b → 696≤b →
      expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4 →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (small : (¬a ∣ expected a b (a+b+1)) → a≤8 → GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (canonical : (¬a ∣ expected a b (a+b+1)) → ∀ s, s<a →
      s*(a+b-2-s+1)≤a*b-expected a b (a+b+1) →
      a*b-expected a b (a+b+1)<(s+1)*(a+b-2-s) →
      a*b-expected a b (a+b+1)≤s*(a+b-2) →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (finite : (¬a ∣ expected a b (a+b+1)) → ((9≤a ∧ a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨
      (25≤a ∧ a<116 ∧ b<696)) → GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hd : a ∣ expected a b (a+b+1)
  · exact third_gap_divisible_grid104 ha hab hd
  by_cases hs : a≤8
  · exact small hd hs
  apply third_route_elim_literal101 ha hab (small hd)
  · intro hw he
    exact third_gap_direct_four_grid103 (by omega) hw he
  · exact canonical hd
  · exact analyticInput
  · exact finite hd

#print axioms third_gap_grid_with_analytic104
end RectangularH3.EarlyTransport46

