import FourGapShortRoutes106
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import Lean.Elab.Tactic.Omega

namespace RectangularH3.EarlyTransport46
open Split26 SplitRoute26

theorem third_gap_four_short106 (b : Nat) (hb : 4≤b) (hhi : b≤16) :
    GridSpan 4 b (4+b+1) (expected 4 b (4+b+1)) := by
  have h : b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_of_realized (route_sound small_realized four106_route_4_4_9)
  · exact grid_of_realized (route_sound small_realized four106_route_4_5_10)
  · exact grid_of_realized (route_sound small_realized four106_route_4_6_11)
  · exact grid_of_realized (route_sound small_realized four106_route_4_7_12)
  · exact grid_of_realized (route_sound small_realized four106_route_4_8_13)
  · exact grid_of_realized (route_sound small_realized four106_route_4_9_14)
  · exact grid_of_realized (route_sound small_realized four106_route_4_10_15)
  · exact grid_of_realized (route_sound small_realized four106_route_4_11_16)
  · exact grid_of_realized (route_sound small_realized four106_route_4_12_17)
  · exact grid_of_realized (route_sound small_realized four106_route_4_13_18)
  · exact grid_of_realized (route_sound small_realized four106_route_4_14_19)
  · exact grid_of_realized (route_sound small_realized four106_route_4_15_20)
  · exact grid_of_realized (route_sound small_realized four106_route_4_16_21)

#print axioms third_gap_four_short106
end RectangularH3.EarlyTransport46
