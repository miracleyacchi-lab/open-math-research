import PairWingLeavesD39
import SplitLeaf26
import PairAssembly39
import PairDoubleAssembly39
import PairLowDouble40

namespace RectangularH3.Split26.Pair39.WingD
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem cell_13_18_30 : GridSpan 13 18 30 119 := by
  apply grid_of_realized
  apply realized_bc
  refine double_assembly 13 15 15 5 13 33 46 40 11 22 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 12 15 3 10 0 2 23 11 45 14
      (route_sound small_realized leaf_13_18_30_4)
      (route_sound small_realized leaf_13_18_30_5)
      (route_sound small_realized leaf_13_18_30_6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 12 15 10 3 30 7 27 22 9 11
      (route_sound small_realized leaf_13_18_30_7)
      (route_sound small_realized leaf_13_18_30_8)
      (route_sound small_realized leaf_13_18_30_9) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine double_ready 12 5 25 5 4 29 3 14 18 47
      (route_sound small_realized leaf_13_18_30_0)
      (route_sound small_realized leaf_13_18_30_1)
      (route_sound small_realized leaf_13_18_30_2)
      (route_sound small_realized leaf_13_18_30_3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_13_18_30

theorem cell_16_41_54 : GridSpan 16 41 54 325 := by
  apply grid_of_realized
  apply realized_ab
  refine double_assembly 41 2 14 2 52 12 40 273 0 12 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 40 2 1 51 0 0 0 0 39 272
      (route_sound small_realized leaf_16_41_54_4)
      (route_sound small_realized leaf_16_41_54_5)
      (route_sound small_realized leaf_16_41_54_6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 40 14 12 40 56 7 24 12 216 8
      (route_sound small_realized leaf_16_41_54_7)
      (route_sound small_realized leaf_16_41_54_8)
      (route_sound small_realized leaf_16_41_54_9) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine double_ready 40 3 13 2 3 9 0 41 7 261
      (route_sound small_realized leaf_16_41_54_0)
      (route_sound small_realized leaf_16_41_54_1)
      (route_sound small_realized leaf_16_41_54_2)
      (route_sound small_realized leaf_16_41_54_3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_41_54

theorem cell_17_21_35 : GridSpan 17 21 35 176 := by
  apply grid_of_realized
  refine double_assembly 17 8 13 2 33 10 59 107 10 0 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 16 8 2 31 0 1 12 10 58 93
      (route_sound small_realized leaf_17_21_35_4)
      (route_sound small_realized leaf_17_21_35_5)
      (route_sound small_realized leaf_17_21_35_6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 16 13 4 29 0 3 29 0 106 26
      (route_sound small_realized leaf_17_21_35_7)
      (route_sound small_realized leaf_17_21_35_8)
      (route_sound small_realized leaf_17_21_35_9) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine double_ready 16 2 19 2 1 9 0 13 13 136
      (route_sound small_realized leaf_17_21_35_0)
      (route_sound small_realized leaf_17_21_35_1)
      (route_sound small_realized leaf_17_21_35_2)
      (route_sound small_realized leaf_17_21_35_3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_17_21_35

end RectangularH3.Split26.Pair39.WingD
