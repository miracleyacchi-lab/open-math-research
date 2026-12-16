import PairWingLeavesC39
import SplitLeaf26
import PairAssembly39
import PairNested39

namespace RectangularH3.Split26.Pair39.WingC
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem cell_21_26_34 : GridSpan 21 26 34 235 := by
  apply grid_of_realized
  refine single_assembly 21 13 13 11 23 76 91 68 17 59 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 20 13 15 8 52 10 49 17 38 8
      (route_sound small_realized leaf_21_26_34_2)
      (route_sound small_realized leaf_21_26_34_3)
      (route_sound small_realized leaf_21_26_34_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 20 13 6 17 0 5 59 59 67 26
      (route_sound small_realized leaf_21_26_34_5)
      (route_sound small_realized leaf_21_26_34_6)
      (route_sound small_realized leaf_21_26_34_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 21 25 11 76 13 144
      (route_sound small_realized leaf_21_26_34_0)
      (route_sound small_realized leaf_21_26_34_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_21_26_34

theorem cell_21_28_35 : GridSpan 21 28 35 251 := by
  apply grid_of_realized
  refine single_assembly 21 14 14 6 29 43 117 91 0 43 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 20 14 4 25 1 3 42 0 115 45
      (route_sound small_realized leaf_21_28_35_3)
      (route_sound small_realized leaf_21_28_35_4)
      (route_sound small_realized leaf_21_28_35_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 20 14 3 26 0 2 29 43 90 85
      (route_sound small_realized leaf_21_28_35_6)
      (route_sound small_realized leaf_21_28_35_7)
      (route_sound small_realized leaf_21_28_35_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 20 12 16 6 5 38 10 133 63
      (route_sound small_realized leaf_21_28_35_0)
      (route_sound small_realized leaf_21_28_35_1)
      (route_sound small_realized leaf_21_28_35_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_21_28_35

theorem cell_21_62_82 : GridSpan 21 62 82 655 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 21 41 41 39 23 412 156 87 143 269 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 20 41 19 4 123 15 63 143 32 8
      (route_sound small_realized leaf_21_62_82_3)
      (route_sound small_realized leaf_21_62_82_4)
      (route_sound small_realized leaf_21_62_82_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 20 41 14 9 41 12 98 269 45 45
      (route_sound small_realized leaf_21_62_82_6)
      (route_sound small_realized leaf_21_62_82_7)
      (route_sound small_realized leaf_21_62_82_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 20 54 28 39 233 179 47 168 26
      (route_sound small_realized leaf_21_62_82_0)
      (route_sound small_realized leaf_21_62_82_1)
      (route_sound small_realized leaf_21_62_82_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_21_62_82

theorem cell_22_23_41 : GridSpan 22 23 41 247 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 22 19 22 19 4 204 20 23 94 110 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 19 3 1 19 1 5 94 0 16
      (route_sound small_realized leaf_22_23_41_3)
      (route_sound small_realized leaf_22_23_41_4)
      (route_sound small_realized leaf_22_23_41_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 22 3 1 22 1 2 110 0 16
      (route_sound small_realized leaf_22_23_41_6)
      (route_sound small_realized leaf_22_23_41_7)
      (route_sound small_realized leaf_22_23_41_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 21 19 22 19 94 110 13 6 22
      (route_sound small_realized leaf_22_23_41_0)
      (route_sound small_realized leaf_22_23_41_1)
      (route_sound small_realized leaf_22_23_41_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_23_41

theorem cell_22_26_37 : GridSpan 22 26 37 255 := by
  apply grid_of_realized
  refine single_assembly 22 13 13 9 28 62 114 79 1 61 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 13 3 25 0 2 34 1 113 42
      (route_sound small_realized leaf_22_26_37_2)
      (route_sound small_realized leaf_22_26_37_3)
      (route_sound small_realized leaf_22_26_37_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 13 2 26 0 1 18 61 78 94
      (route_sound small_realized leaf_22_26_37_5)
      (route_sound small_realized leaf_22_26_37_6)
      (route_sound small_realized leaf_22_26_37_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 22 25 9 62 14 177
      (route_sound small_realized leaf_22_26_37_0)
      (route_sound small_realized leaf_22_26_37_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_26_37

theorem cell_22_28_33 : GridSpan 22 28 33 251 := by
  apply grid_of_realized
  refine single_assembly 22 14 14 5 28 38 110 103 13 25 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 14 6 22 0 5 71 13 109 26
      (route_sound small_realized leaf_22_28_33_3)
      (route_sound small_realized leaf_22_28_33_4)
      (route_sound small_realized leaf_22_28_33_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 14 2 26 1 1 19 25 101 89
      (route_sound small_realized leaf_22_28_33_6)
      (route_sound small_realized leaf_22_28_33_7)
      (route_sound small_realized leaf_22_28_33_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 21 13 15 5 4 34 11 154 46
      (route_sound small_realized leaf_22_28_33_0)
      (route_sound small_realized leaf_22_28_33_1)
      (route_sound small_realized leaf_22_28_33_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_28_33

theorem cell_22_41_45 : GridSpan 22 41 45 383 := by
  apply grid_of_realized
  refine single_assembly 22 20 21 2 43 17 178 188 9 8 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 20 23 20 60 19 149 9 117 19
      (route_sound small_realized leaf_22_41_45_2)
      (route_sound small_realized leaf_22_41_45_3)
      (route_sound small_realized leaf_22_41_45_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 21 2 41 5 1 12 8 182 164
      (route_sound small_realized leaf_22_41_45_5)
      (route_sound small_realized leaf_22_41_45_6)
      (route_sound small_realized leaf_22_41_45_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 22 40 2 17 12 352
      (route_sound small_realized leaf_22_41_45_0)
      (route_sound small_realized leaf_22_41_45_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_41_45

theorem cell_22_43_55 : GridSpan 22 43 55 441 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 22 27 28 4 39 41 205 195 7 34 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 27 18 21 54 15 143 7 150 36
      (route_sound small_realized leaf_22_43_55_3)
      (route_sound small_realized leaf_22_43_55_4)
      (route_sound small_realized leaf_22_43_55_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 28 4 35 1 3 48 34 193 153
      (route_sound small_realized leaf_22_43_55_6)
      (route_sound small_realized leaf_22_43_55_7)
      (route_sound small_realized leaf_22_43_55_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 21 27 28 4 3 38 25 272 101
      (route_sound small_realized leaf_22_43_55_0)
      (route_sound small_realized leaf_22_43_55_1)
      (route_sound small_realized leaf_22_43_55_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_43_55

theorem cell_22_44_54 : GridSpan 22 44 54 443 := by
  apply grid_of_realized
  refine single_assembly 22 22 22 5 49 41 212 190 5 36 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 22 21 28 44 18 150 5 167 21
      (route_sound small_realized leaf_22_44_54_3)
      (route_sound small_realized leaf_22_44_54_4)
      (route_sound small_realized leaf_22_44_54_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 22 8 41 22 6 43 36 167 162
      (route_sound small_realized leaf_22_44_54_6)
      (route_sound small_realized leaf_22_44_54_7)
      (route_sound small_realized leaf_22_44_54_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 21 24 20 5 4 37 22 287 91
      (route_sound small_realized leaf_22_44_54_0)
      (route_sound small_realized leaf_22_44_54_1)
      (route_sound small_realized leaf_22_44_54_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_44_54

theorem cell_22_47_62 : GridSpan 22 47 62 497 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 22 34 28 7 40 74 259 164 0 74 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 34 16 24 69 13 105 0 189 45
      (route_sound small_realized leaf_22_47_62_3)
      (route_sound small_realized leaf_22_47_62_4)
      (route_sound small_realized leaf_22_47_62_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 28 4 36 2 3 45 74 161 210
      (route_sound small_realized leaf_22_47_62_6)
      (route_sound small_realized leaf_22_47_62_7)
      (route_sound small_realized leaf_22_47_62_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 21 31 31 7 6 68 29 300 92
      (route_sound small_realized leaf_22_47_62_0)
      (route_sound small_realized leaf_22_47_62_1)
      (route_sound small_realized leaf_22_47_62_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_47_62

theorem cell_22_51_69 : GridSpan 22 51 69 553 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 22 34 35 19 32 206 231 116 4 202 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 21 34 6 26 0 5 83 4 230 27
      (route_sound small_realized leaf_22_51_69_3)
      (route_sound small_realized leaf_22_51_69_4)
      (route_sound small_realized leaf_22_51_69_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 21 35 17 15 35 15 147 202 80 68
      (route_sound small_realized leaf_22_51_69_6)
      (route_sound small_realized leaf_22_51_69_7)
      (route_sound small_realized leaf_22_51_69_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 21 38 31 19 56 150 34 273 38
      (route_sound small_realized leaf_22_51_69_0)
      (route_sound small_realized leaf_22_51_69_1)
      (route_sound small_realized leaf_22_51_69_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_22_51_69

theorem cell_23_26_30 : GridSpan 23 26 30 233 := by
  apply grid_of_realized
  refine single_assembly 23 13 13 17 13 132 57 44 49 83 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 22 13 3 10 13 1 6 49 43 36
      (route_sound small_realized leaf_23_26_30_3)
      (route_sound small_realized leaf_23_26_30_4)
      (route_sound small_realized leaf_23_26_30_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 22 13 11 2 39 7 33 83 4 16
      (route_sound small_realized leaf_23_26_30_6)
      (route_sound small_realized leaf_23_26_30_7)
      (route_sound small_realized leaf_23_26_30_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 22 12 14 17 50 82 8 61 30
      (route_sound small_realized leaf_23_26_30_0)
      (route_sound small_realized leaf_23_26_30_1)
      (route_sound small_realized leaf_23_26_30_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_23_26_30

theorem cell_23_51_55 : GridSpan 23 51 55 508 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 23 27 28 25 26 249 192 67 5 244 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 22 27 11 15 81 7 19 5 110 40
      (route_sound small_realized leaf_23_51_55_2)
      (route_sound small_realized leaf_23_51_55_3)
      (route_sound small_realized leaf_23_51_55_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 22 28 12 14 28 10 81 244 38 100
      (route_sound small_realized leaf_23_51_55_5)
      (route_sound small_realized leaf_23_51_55_6)
      (route_sound small_realized leaf_23_51_55_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 23 54 25 249 12 245
      (route_sound small_realized leaf_23_51_55_0)
      (route_sound small_realized leaf_23_51_55_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_23_51_55

theorem cell_23_51_61 : GridSpan 23 51 61 538 := by
  apply grid_of_realized
  refine single_assembly 23 25 26 11 50 97 206 235 62 35 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 22 25 10 40 25 8 66 62 180 160
      (route_sound small_realized leaf_23_51_61_3)
      (route_sound small_realized leaf_23_51_61_4)
      (route_sound small_realized leaf_23_51_61_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 22 26 11 39 26 9 80 35 208 116
      (route_sound small_realized leaf_23_51_61_6)
      (route_sound small_realized leaf_23_51_61_7)
      (route_sound small_realized leaf_23_51_61_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 22 23 28 11 10 87 21 274 144
      (route_sound small_realized leaf_23_51_61_0)
      (route_sound small_realized leaf_23_51_61_1)
      (route_sound small_realized leaf_23_51_61_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_23_51_61

theorem cell_24_34_39 : GridSpan 24 34 39 335 := by
  apply grid_of_realized
  refine single_assembly 24 17 17 17 22 146 130 59 2 144 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 23 17 18 4 102 11 44 2 27 3
      (route_sound small_realized leaf_24_34_39_3)
      (route_sound small_realized leaf_24_34_39_4)
      (route_sound small_realized leaf_24_34_39_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 23 17 4 18 17 2 4 144 41 123
      (route_sound small_realized leaf_24_34_39_6)
      (route_sound small_realized leaf_24_34_39_7)
      (route_sound small_realized leaf_24_34_39_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 23 14 20 17 16 130 12 165 10
      (route_sound small_realized leaf_24_34_39_0)
      (route_sound small_realized leaf_24_34_39_1)
      (route_sound small_realized leaf_24_34_39_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_24_34_39

theorem cell_24_59_64 : GridSpan 24 59 64 625 := by
  apply grid_of_realized
  refine single_assembly 24 29 30 17 47 166 194 265 128 38 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 23 29 22 25 29 20 210 128 164 34
      (route_sound small_realized leaf_24_59_64_3)
      (route_sound small_realized leaf_24_59_64_4)
      (route_sound small_realized leaf_24_59_64_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 23 30 13 34 30 11 115 38 234 67
      (route_sound small_realized leaf_24_59_64_6)
      (route_sound small_realized leaf_24_59_64_7)
      (route_sound small_realized leaf_24_59_64_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 23 33 26 17 16 150 31 400 26
      (route_sound small_realized leaf_24_59_64_0)
      (route_sound small_realized leaf_24_59_64_1)
      (route_sound small_realized leaf_24_59_64_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_24_59_64

end RectangularH3.Split26.Pair39.WingC
