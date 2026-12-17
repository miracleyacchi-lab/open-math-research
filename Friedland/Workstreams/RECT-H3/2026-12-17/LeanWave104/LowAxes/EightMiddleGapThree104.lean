import EightMiddleGapThreeRoutes104
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import Lean.Elab.Tactic.Omega

namespace RectangularH3
open Split26 SplitRoute26

theorem third_gap_eight_middle104 (b : Nat) (hlo : 21≤b) (hhi : b≤37) :
    GridSpan 8 b (8+b+1) (expected 8 b (8+b+1)) := by
  have h : b=21 ∨ b=22 ∨ b=23 ∨ b=24 ∨ b=25 ∨ b=26 ∨ b=27 ∨ b=28 ∨ b=29 ∨ b=30 ∨ b=31 ∨ b=32 ∨ b=33 ∨ b=34 ∨ b=35 ∨ b=36 ∨ b=37 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_of_realized (route_sound small_realized route_8_21_30)
  · exact grid_of_realized (route_sound small_realized route_8_22_31)
  · exact grid_of_realized (route_sound small_realized route_8_23_32)
  · exact grid_of_realized (route_sound small_realized route_8_24_33)
  · exact grid_of_realized (route_sound small_realized route_8_25_34)
  · exact grid_of_realized (route_sound small_realized route_8_26_35)
  · exact grid_of_realized (route_sound small_realized route_8_27_36)
  · exact grid_of_realized (route_sound small_realized route_8_28_37)
  · exact grid_of_realized (route_sound small_realized route_8_29_38)
  · exact grid_of_realized (route_sound small_realized route_8_30_39)
  · exact grid_of_realized (route_sound small_realized route_8_31_40)
  · exact grid_of_realized (route_sound small_realized route_8_32_41)
  · exact grid_of_realized (route_sound small_realized route_8_33_42)
  · exact grid_of_realized (route_sound small_realized route_8_34_43)
  · exact grid_of_realized (route_sound small_realized route_8_35_44)
  · exact grid_of_realized (route_sound small_realized route_8_36_45)
  · exact grid_of_realized (route_sound small_realized route_8_37_46)

#print axioms third_gap_eight_middle104
end RectangularH3
