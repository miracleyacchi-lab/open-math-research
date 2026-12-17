import SixSplitRoutes105
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
namespace RectangularH3.EarlyTransport46
open Split26 SplitRoute26
theorem six_grid_19_105 : GridSpan 6 19 26 61 := grid_of_realized (route_sound small_realized route_6_19_26)
theorem six_grid_20_105 : GridSpan 6 20 27 64 := grid_of_realized (route_sound small_realized route_6_20_27)
theorem six_grid_21_105 : GridSpan 6 21 28 67 := grid_of_realized (route_sound small_realized route_6_21_28)
theorem six_grid_22_105 : GridSpan 6 22 29 70 := grid_of_realized (route_sound small_realized route_6_22_29)
theorem six_grid_23_105 : GridSpan 6 23 30 73 := grid_of_realized (route_sound small_realized route_6_23_30)
theorem six_grid_24_105 : GridSpan 6 24 31 76 := grid_of_realized (route_sound small_realized route_6_24_31)
theorem six_grid_25_105 : GridSpan 6 25 32 79 := grid_of_realized (route_sound small_realized route_6_25_32)
theorem six_grid_26_105 : GridSpan 6 26 33 82 := grid_of_realized (route_sound small_realized route_6_26_33)
theorem six_grid_27_105 : GridSpan 6 27 34 85 := grid_of_realized (route_sound small_realized route_6_27_34)
theorem six_grid_29_105 : GridSpan 6 29 36 91 := grid_of_realized (route_sound small_realized route_6_29_36)
theorem six_grid_30_105 : GridSpan 6 30 37 94 := grid_of_realized (route_sound small_realized route_6_30_37)
theorem six_middle_checked105 (b : ℕ) (h : b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 ∨ b=25 ∨ b=26 ∨ b=27 ∨ b=29 ∨ b=30) : GridSpan 6 b (b+7) (expected 6 b (b+7)) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact six_grid_19_105
  · exact six_grid_20_105
  · exact six_grid_21_105
  · exact six_grid_22_105
  · exact six_grid_23_105
  · exact six_grid_24_105
  · exact six_grid_25_105
  · exact six_grid_26_105
  · exact six_grid_27_105
  · exact six_grid_29_105
  · exact six_grid_30_105
#print axioms six_middle_checked105
end RectangularH3.EarlyTransport46
