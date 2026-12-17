import ThirdFiveInitialRoutes103
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import Lean.Elab.Tactic.Omega

namespace RectangularH3
open Split26 SplitRoute26

theorem third_five_initial103 (b : Nat) (hlo : 5≤b) (hhi : b≤19) :
    GridSpan 5 b (b+6) (expected 5 b (b+6)) := by
  have h : b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_of_realized (route_sound small_realized route_5_5_11)
  · exact grid_of_realized (route_sound small_realized route_5_6_12)
  · exact grid_of_realized (route_sound small_realized route_5_7_13)
  · exact grid_of_realized (route_sound small_realized route_5_8_14)
  · exact grid_of_realized (route_sound small_realized route_5_9_15)
  · exact grid_of_realized (route_sound small_realized route_5_10_16)
  · exact grid_of_realized (route_sound small_realized route_5_11_17)
  · exact grid_of_realized (route_sound small_realized route_5_12_18)
  · exact grid_of_realized (route_sound small_realized route_5_13_19)
  · exact grid_of_realized (route_sound small_realized route_5_14_20)
  · exact grid_of_realized (route_sound small_realized route_5_15_21)
  · exact grid_of_realized (route_sound small_realized route_5_16_22)
  · exact grid_of_realized (route_sound small_realized route_5_17_23)
  · exact grid_of_realized (route_sound small_realized route_5_18_24)
  · exact grid_of_realized (route_sound small_realized route_5_19_25)

#print axioms third_five_initial103
end RectangularH3
