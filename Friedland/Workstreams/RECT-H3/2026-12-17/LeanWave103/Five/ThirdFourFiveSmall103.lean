import ThirdFourFiveSmallRoutes103
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import Lean.Elab.Tactic.Omega

namespace RectangularH3
open Split26 SplitRoute26

/-- In this short even interval, use precise typed split certificates
at the unchanged critical rank. Includes the single-shift a=5 countercase
(b=24) without changing the geometric slot hypothesis. -/
theorem third_four_five_small103 {b : Nat}
    (hb : 20≤b) (hmax : b≤28) (hp : b%2=0) :
    GridSpan 5 b (5+b+1) (expected 5 b (5+b+1)) := by
  have hcase : b=20 ∨ b=22 ∨ b=24 ∨ b=26 ∨ b=28 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl
  · exact grid_of_realized (route_sound small_realized route_5_20_26)
  · exact grid_of_realized (route_sound small_realized route_5_22_28)
  · exact grid_of_realized (route_sound small_realized route_5_24_30)
  · exact grid_of_realized (route_sound small_realized route_5_26_32)
  · exact grid_of_realized (route_sound small_realized route_5_28_34)

#print axioms third_four_five_small103
end RectangularH3
