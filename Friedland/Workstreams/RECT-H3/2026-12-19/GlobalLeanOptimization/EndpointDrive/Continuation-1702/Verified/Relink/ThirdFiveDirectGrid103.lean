import ThirdFiveGridAssembly103
import ThirdCanonicalActualPacketWidth103
import ThirdFourFiveSmall103

namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem third_gap_five_direct_grid103 {b : Nat}
    (hfour : expected 5 b (5+b+1)=(5*(2*b+3)) ⌈/⌉ 4) :
    GridSpan 5 b (5+b+1) (expected 5 b (5+b+1)) := by
  by_cases hb : 29≤b
  · exact third_five_grid_assembly103 hb hfour (fun ha M roster d Q w plan bm ct hfull hc hs hk hx =>
      grid_of_actual_width_canonical_plan103 ha M roster d Q w plan bm ct hfull hc hs hk hx)
  · have h := third_four_five_small_parity103 hfour (by omega)
    exact third_four_five_small103 h.1 (by omega) h.2

#print axioms third_gap_five_direct_grid103
end RectangularH3.EarlyTransport46
