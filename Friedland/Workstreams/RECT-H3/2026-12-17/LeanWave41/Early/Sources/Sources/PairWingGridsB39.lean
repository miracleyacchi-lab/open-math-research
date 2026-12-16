import PairWingLeavesB39
import SplitLeaf26
import PairAssembly39
import PairNested39

namespace RectangularH3.Split26.Pair39.WingB
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem cell_17_24_35 : GridSpan 17 24 35 193 := by
  apply grid_of_realized
  refine single_assembly 17 11 13 2 33 11 80 102 10 1 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 16 11 4 29 0 3 29 10 79 69
      (route_sound small_realized leaf_17_24_35_2)
      (route_sound small_realized leaf_17_24_35_3)
      (route_sound small_realized leaf_17_24_35_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 16 13 2 31 1 1 12 1 100 66
      (route_sound small_realized leaf_17_24_35_5)
      (route_sound small_realized leaf_17_24_35_6)
      (route_sound small_realized leaf_17_24_35_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 17 23 2 11 10 170
      (route_sound small_realized leaf_17_24_35_0)
      (route_sound small_realized leaf_17_24_35_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_17_24_35

theorem cell_17_59_69 : GridSpan 17 59 69 484 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 17 34 35 5 54 41 202 241 41 0 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 16 34 8 46 35 6 20 41 166 214
      (route_sound small_realized leaf_17_59_69_3)
      (route_sound small_realized leaf_17_59_69_4)
      (route_sound small_realized leaf_17_59_69_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 16 35 3 51 0 2 26 0 240 173
      (route_sound small_realized leaf_17_59_69_6)
      (route_sound small_realized leaf_17_59_69_7)
      (route_sound small_realized leaf_17_59_69_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 16 34 35 5 9 32 31 230 180
      (route_sound small_realized leaf_17_59_69_0)
      (route_sound small_realized leaf_17_59_69_1)
      (route_sound small_realized leaf_17_59_69_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_17_59_69

theorem cell_18_19_29 : GridSpan 18 19 29 155 := by
  apply grid_of_realized
  refine single_assembly 18 8 11 3 26 16 59 80 6 10 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 17 8 2 24 0 1 15 6 58 63
      (route_sound small_realized leaf_18_19_29_3)
      (route_sound small_realized leaf_18_19_29_4)
      (route_sound small_realized leaf_18_19_29_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 17 11 9 17 11 7 51 10 68 0
      (route_sound small_realized leaf_18_19_29_6)
      (route_sound small_realized leaf_18_19_29_7)
      (route_sound small_realized leaf_18_19_29_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 17 9 10 3 2 14 7 92 38
      (route_sound small_realized leaf_18_19_29_0)
      (route_sound small_realized leaf_18_19_29_1)
      (route_sound small_realized leaf_18_19_29_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_18_19_29

theorem cell_18_20_26 : GridSpan 18 20 26 151 := by
  apply grid_of_realized
  refine single_assembly 18 10 10 5 21 29 63 59 11 18 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 17 10 4 17 0 3 36 11 62 19
      (route_sound small_realized leaf_18_20_26_2)
      (route_sound small_realized leaf_18_20_26_3)
      (route_sound small_realized leaf_18_20_26_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 17 10 5 16 0 4 44 18 58 14
      (route_sound small_realized leaf_18_20_26_5)
      (route_sound small_realized leaf_18_20_26_6)
      (route_sound small_realized leaf_18_20_26_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 18 19 5 29 11 109
      (route_sound small_realized leaf_18_20_26_0)
      (route_sound small_realized leaf_18_20_26_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_18_20_26

theorem cell_18_29_38 : GridSpan 18 29 38 239 := by
  apply grid_of_realized
  refine single_assembly 18 14 15 7 31 44 91 104 26 18 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 17 14 11 20 14 9 64 26 76 30
      (route_sound small_realized leaf_18_29_38_3)
      (route_sound small_realized leaf_18_29_38_4)
      (route_sound small_realized leaf_18_29_38_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 17 15 15 16 30 12 71 18 73 7
      (route_sound small_realized leaf_18_29_38_6)
      (route_sound small_realized leaf_18_29_38_7)
      (route_sound small_realized leaf_18_29_38_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 17 11 18 7 6 38 9 98 86
      (route_sound small_realized leaf_18_29_38_0)
      (route_sound small_realized leaf_18_29_38_1)
      (route_sound small_realized leaf_18_29_38_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_18_29_38

theorem cell_18_35_38 : GridSpan 18 35 38 269 := by
  apply grid_of_realized
  refine single_assembly 18 17 18 13 25 92 112 65 2 90 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 17 17 3 22 0 2 29 2 111 33
      (route_sound small_realized leaf_18_35_38_3)
      (route_sound small_realized leaf_18_35_38_4)
      (route_sound small_realized leaf_18_35_38_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 17 18 15 10 18 13 91 90 46 7
      (route_sound small_realized leaf_18_35_38_6)
      (route_sound small_realized leaf_18_35_38_7)
      (route_sound small_realized leaf_18_35_38_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 17 15 20 13 12 80 13 122 40
      (route_sound small_realized leaf_18_35_38_0)
      (route_sound small_realized leaf_18_35_38_1)
      (route_sound small_realized leaf_18_35_38_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_18_35_38

theorem cell_18_62_64 : GridSpan 18 62 64 503 := by
  apply grid_of_realized
  refine single_assembly 18 31 31 7 57 55 240 208 7 48 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 17 31 15 42 0 14 134 7 239 59
      (route_sound small_realized leaf_18_62_64_2)
      (route_sound small_realized leaf_18_62_64_3)
      (route_sound small_realized leaf_18_62_64_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 17 31 2 55 0 1 16 48 207 222
      (route_sound small_realized leaf_18_62_64_5)
      (route_sound small_realized leaf_18_62_64_6)
      (route_sound small_realized leaf_18_62_64_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 18 61 7 55 9 437
      (route_sound small_realized leaf_18_62_64_0)
      (route_sound small_realized leaf_18_62_64_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_18_62_64

theorem cell_18_64_77 : GridSpan 18 64 77 565 := by
  apply grid_of_realized
  refine single_assembly 18 23 41 3 74 22 200 343 2 20 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 17 23 3 71 0 2 23 2 199 317
      (route_sound small_realized leaf_18_64_77_3)
      (route_sound small_realized leaf_18_64_77_4)
      (route_sound small_realized leaf_18_64_77_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 17 41 23 51 82 20 74 20 260 105
      (route_sound small_realized leaf_18_64_77_6)
      (route_sound small_realized leaf_18_64_77_7)
      (route_sound small_realized leaf_18_64_77_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 17 33 31 3 5 17 30 288 223
      (route_sound small_realized leaf_18_64_77_0)
      (route_sound small_realized leaf_18_64_77_1)
      (route_sound small_realized leaf_18_64_77_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_18_64_77

theorem cell_19_20_29 : GridSpan 19 20 29 167 := by
  apply grid_of_realized
  refine single_assembly 19 9 11 4 25 23 68 76 5 18 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 18 9 2 23 0 1 17 5 67 57
      (route_sound small_realized leaf_19_20_29_2)
      (route_sound small_realized leaf_19_20_29_3)
      (route_sound small_realized leaf_19_20_29_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 18 11 12 13 22 9 57 18 53 1
      (route_sound small_realized leaf_19_20_29_5)
      (route_sound small_realized leaf_19_20_29_6)
      (route_sound small_realized leaf_19_20_29_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 19 19 4 23 12 130
      (route_sound small_realized leaf_19_20_29_0)
      (route_sound small_realized leaf_19_20_29_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_19_20_29

theorem cell_19_23_37 : GridSpan 19 23 37 210 := by
  apply grid_of_realized
  refine single_assembly 19 3 20 3 34 17 24 169 4 13 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 18 3 2 32 0 1 11 4 23 156
      (route_sound small_realized leaf_19_23_37_2)
      (route_sound small_realized leaf_19_23_37_3)
      (route_sound small_realized leaf_19_23_37_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 18 20 2 32 0 1 16 13 168 6
      (route_sound small_realized leaf_19_23_37_5)
      (route_sound small_realized leaf_19_23_37_6)
      (route_sound small_realized leaf_19_23_37_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 19 22 3 17 12 179
      (route_sound small_realized leaf_19_23_37_0)
      (route_sound small_realized leaf_19_23_37_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_19_23_37

theorem cell_19_26_39 : GridSpan 19 26 39 235 := by
  apply grid_of_realized
  apply realized_ab
  apply realized_bc
  refine single_assembly 26 19 20 11 8 136 60 39 19 117 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 25 19 5 3 38 2 18 19 21 18
      (route_sound small_realized leaf_19_26_39_3)
      (route_sound small_realized leaf_19_26_39_4)
      (route_sound small_realized leaf_19_26_39_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 25 20 3 5 3 2 43 117 35 14
      (route_sound small_realized leaf_19_26_39_6)
      (route_sound small_realized leaf_19_26_39_7)
      (route_sound small_realized leaf_19_26_39_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 25 14 25 11 32 104 10 77 10
      (route_sound small_realized leaf_19_26_39_0)
      (route_sound small_realized leaf_19_26_39_1)
      (route_sound small_realized leaf_19_26_39_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_19_26_39

theorem cell_19_30_42 : GridSpan 19 30 42 269 := by
  apply grid_of_realized
  refine single_assembly 19 8 22 5 37 32 67 170 3 29 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 18 8 4 33 0 3 34 3 66 132
      (route_sound small_realized leaf_19_30_42_3)
      (route_sound small_realized leaf_19_30_42_4)
      (route_sound small_realized leaf_19_30_42_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 18 22 6 31 22 4 14 29 147 48
      (route_sound small_realized leaf_19_30_42_6)
      (route_sound small_realized leaf_19_30_42_7)
      (route_sound small_realized leaf_19_30_42_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 18 13 17 5 4 28 11 133 91
      (route_sound small_realized leaf_19_30_42_0)
      (route_sound small_realized leaf_19_30_42_1)
      (route_sound small_realized leaf_19_30_42_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_19_30_42

theorem cell_20_25_40 : GridSpan 20 25 40 241 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 20 20 20 11 14 106 85 50 13 93 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 19 20 7 7 41 4 21 13 43 24
      (route_sound small_realized leaf_20_25_40_3)
      (route_sound small_realized leaf_20_25_40_4)
      (route_sound small_realized leaf_20_25_40_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 19 20 8 6 20 6 56 93 29 22
      (route_sound small_realized leaf_20_25_40_6)
      (route_sound small_realized leaf_20_25_40_7)
      (route_sound small_realized leaf_20_25_40_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 19 15 25 11 10 96 13 114 6
      (route_sound small_realized leaf_20_25_40_0)
      (route_sound small_realized leaf_20_25_40_1)
      (route_sound small_realized leaf_20_25_40_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_20_25_40

theorem cell_20_26_38 : GridSpan 20 26 38 241 := by
  apply grid_of_realized
  refine single_assembly 20 13 13 3 35 19 112 110 8 11 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 19 13 6 29 1 5 54 8 110 50
      (route_sound small_realized leaf_20_26_38_3)
      (route_sound small_realized leaf_20_26_38_4)
      (route_sound small_realized leaf_20_26_38_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 19 13 12 23 13 10 84 11 96 17
      (route_sound small_realized leaf_20_26_38_6)
      (route_sound small_realized leaf_20_26_38_7)
      (route_sound small_realized leaf_20_26_38_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 19 14 12 3 2 17 12 163 45
      (route_sound small_realized leaf_20_26_38_0)
      (route_sound small_realized leaf_20_26_38_1)
      (route_sound small_realized leaf_20_26_38_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_20_26_38

theorem cell_20_33_46 : GridSpan 20 33 46 313 := by
  apply grid_of_realized
  refine single_assembly 20 16 17 5 41 34 137 142 14 20 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 19 16 9 32 16 7 51 14 120 83
      (route_sound small_realized leaf_20_33_46_2)
      (route_sound small_realized leaf_20_33_46_3)
      (route_sound small_realized leaf_20_33_46_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 19 17 17 24 34 14 91 20 107 31
      (route_sound small_realized leaf_20_33_46_5)
      (route_sound small_realized leaf_20_33_46_6)
      (route_sound small_realized leaf_20_33_46_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 20 32 5 34 12 265
      (route_sound small_realized leaf_20_33_46_0)
      (route_sound small_realized leaf_20_33_46_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_20_33_46

theorem cell_20_37_47 : GridSpan 20 37 47 341 := by
  apply grid_of_realized
  refine single_assembly 20 16 21 4 43 29 136 176 11 18 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 19 16 5 38 16 3 14 11 119 158
      (route_sound small_realized leaf_20_37_47_3)
      (route_sound small_realized leaf_20_37_47_4)
      (route_sound small_realized leaf_20_37_47_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 19 21 5 38 21 3 9 18 154 123
      (route_sound small_realized leaf_20_37_47_6)
      (route_sound small_realized leaf_20_37_47_7)
      (route_sound small_realized leaf_20_37_47_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 19 17 20 4 3 26 15 183 112
      (route_sound small_realized leaf_20_37_47_0)
      (route_sound small_realized leaf_20_37_47_1)
      (route_sound small_realized leaf_20_37_47_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_20_37_47

theorem cell_20_40_56 : GridSpan 20 40 56 393 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 20 28 28 17 23 167 152 74 14 153 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 19 28 8 15 28 6 58 14 123 9
      (route_sound small_realized leaf_20_40_56_3)
      (route_sound small_realized leaf_20_40_56_4)
      (route_sound small_realized leaf_20_40_56_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 19 28 13 10 28 11 95 153 45 45
      (route_sound small_realized leaf_20_40_56_6)
      (route_sound small_realized leaf_20_40_56_7)
      (route_sound small_realized leaf_20_40_56_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 19 34 22 17 67 100 29 177 18
      (route_sound small_realized leaf_20_40_56_0)
      (route_sound small_realized leaf_20_40_56_1)
      (route_sound small_realized leaf_20_40_56_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_20_40_56

theorem cell_20_41_42 : GridSpan 20 41 42 341 := by
  apply grid_of_realized
  refine single_assembly 20 20 21 17 25 138 137 66 2 136 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 19 20 17 8 100 11 18 2 36 36
      (route_sound small_realized leaf_20_41_42_3)
      (route_sound small_realized leaf_20_41_42_4)
      (route_sound small_realized leaf_20_41_42_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 19 21 10 15 21 8 54 136 44 74
      (route_sound small_realized leaf_20_41_42_6)
      (route_sound small_realized leaf_20_41_42_7)
      (route_sound small_realized leaf_20_41_42_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 19 17 24 17 16 122 15 152 34
      (route_sound small_realized leaf_20_41_42_0)
      (route_sound small_realized leaf_20_41_42_1)
      (route_sound small_realized leaf_20_41_42_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_20_41_42

theorem cell_20_49_60 : GridSpan 20 49 60 463 := by
  apply grid_of_realized
  refine single_assembly 20 23 26 7 53 54 190 219 28 26 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 19 23 11 42 23 9 63 28 166 146
      (route_sound small_realized leaf_20_49_60_3)
      (route_sound small_realized leaf_20_49_60_4)
      (route_sound small_realized leaf_20_49_60_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 19 26 15 38 26 13 99 26 192 77
      (route_sound small_realized leaf_20_49_60_6)
      (route_sound small_realized leaf_20_49_60_7)
      (route_sound small_realized leaf_20_49_60_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 19 23 26 7 6 48 21 238 148
      (route_sound small_realized leaf_20_49_60_0)
      (route_sound small_realized leaf_20_49_60_1)
      (route_sound small_realized leaf_20_49_60_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_20_49_60

end RectangularH3.Split26.Pair39.WingB
