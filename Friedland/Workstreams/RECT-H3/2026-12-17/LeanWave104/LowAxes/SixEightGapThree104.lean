import SixEightGapThreeRoutes104
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import Lean.Elab.Tactic.Omega

namespace RectangularH3
open Split26 SplitRoute26

theorem third_gap_low_widths_6_104 (b : Nat) (hlo : 6≤b) (hhi : b≤18) :
    GridSpan 6 b (6+b+1) (expected 6 b (6+b+1)) := by
  have h : b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_of_realized (route_sound small_realized route_6_6_13)
  · exact grid_of_realized (route_sound small_realized route_6_7_14)
  · exact grid_of_realized (route_sound small_realized route_6_8_15)
  · exact grid_of_realized (route_sound small_realized route_6_9_16)
  · exact grid_of_realized (route_sound small_realized route_6_10_17)
  · exact grid_of_realized (route_sound small_realized route_6_11_18)
  · exact grid_of_realized (route_sound small_realized route_6_12_19)
  · exact grid_of_realized (route_sound small_realized route_6_13_20)
  · exact grid_of_realized (route_sound small_realized route_6_14_21)
  · exact grid_of_realized (route_sound small_realized route_6_15_22)
  · exact grid_of_realized (route_sound small_realized route_6_16_23)
  · exact grid_of_realized (route_sound small_realized route_6_17_24)
  · exact grid_of_realized (route_sound small_realized route_6_18_25)

#print axioms third_gap_low_widths_6_104

theorem third_gap_low_widths_7_104 (b : Nat) (hlo : 7≤b) (hhi : b≤19) :
    GridSpan 7 b (7+b+1) (expected 7 b (7+b+1)) := by
  have h : b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_of_realized (route_sound small_realized route_7_7_15)
  · exact grid_of_realized (route_sound small_realized route_7_8_16)
  · exact grid_of_realized (route_sound small_realized route_7_9_17)
  · exact grid_of_realized (route_sound small_realized route_7_10_18)
  · exact grid_of_realized (route_sound small_realized route_7_11_19)
  · exact grid_of_realized (route_sound small_realized route_7_12_20)
  · exact grid_of_realized (route_sound small_realized route_7_13_21)
  · exact grid_of_realized (route_sound small_realized route_7_14_22)
  · exact grid_of_realized (route_sound small_realized route_7_15_23)
  · exact grid_of_realized (route_sound small_realized route_7_16_24)
  · exact grid_of_realized (route_sound small_realized route_7_17_25)
  · exact grid_of_realized (route_sound small_realized route_7_18_26)
  · exact grid_of_realized (route_sound small_realized route_7_19_27)

#print axioms third_gap_low_widths_7_104

theorem third_gap_low_widths_8_104 (b : Nat) (hlo : 8≤b) (hhi : b≤20) :
    GridSpan 8 b (8+b+1) (expected 8 b (8+b+1)) := by
  have h : b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 ∨ b=20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_of_realized (route_sound small_realized route_8_8_17)
  · exact grid_of_realized (route_sound small_realized route_8_9_18)
  · exact grid_of_realized (route_sound small_realized route_8_10_19)
  · exact grid_of_realized (route_sound small_realized route_8_11_20)
  · exact grid_of_realized (route_sound small_realized route_8_12_21)
  · exact grid_of_realized (route_sound small_realized route_8_13_22)
  · exact grid_of_realized (route_sound small_realized route_8_14_23)
  · exact grid_of_realized (route_sound small_realized route_8_15_24)
  · exact grid_of_realized (route_sound small_realized route_8_16_25)
  · exact grid_of_realized (route_sound small_realized route_8_17_26)
  · exact grid_of_realized (route_sound small_realized route_8_18_27)
  · exact grid_of_realized (route_sound small_realized route_8_19_28)
  · exact grid_of_realized (route_sound small_realized route_8_20_29)

#print axioms third_gap_low_widths_8_104

end RectangularH3
