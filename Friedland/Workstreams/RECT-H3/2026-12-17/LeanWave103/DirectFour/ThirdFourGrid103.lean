import ThirdFourGridAssembly103
import EarlyCanonicalPurePhysical101

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Direct-four third-gap theorem on the original integer grid.
This branch needs neither a symbolic rank hypothesis nor any auxiliary
geometric assumption. The only rank equality is the paper's explicit
arithmetic direct-four gate. -/
theorem third_gap_direct_four_grid103 {a b : ℕ} (ha : 6≤a) (hb : 17≤b)
    (hfour : expected a b (a+b+1)=(a*(2*b+3)) ⌈/⌉ 4) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_four_grid_assembly103 ha hb hfour fun h M roster d Q w plan bm ct full hc hs hk hx =>
    grid_of_canonical_pure_physical_plan101 h M roster d Q w plan bm ct full hc hs hk hx

#print axioms third_gap_direct_four_grid103
end RectangularH3.EarlyTransport46
