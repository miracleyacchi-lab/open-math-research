import PairWingLeavesA39
import SplitLeaf26
import PairAssembly39
import PairNested39

namespace RectangularH3.Split26.Pair39.WingA
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem cell_13_24_26 : GridSpan 13 24 26 133 := by
  apply grid_of_realized
  refine single_assembly 13 11 13 9 17 46 46 41 11 35 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 12 11 6 11 11 4 18 11 34 18
      (route_sound small_realized leaf_13_24_26_3)
      (route_sound small_realized leaf_13_24_26_4)
      (route_sound small_realized leaf_13_24_26_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 12 13 5 12 0 4 29 35 40 12
      (route_sound small_realized leaf_13_24_26_6)
      (route_sound small_realized leaf_13_24_26_7)
      (route_sound small_realized leaf_13_24_26_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 12 10 14 9 8 38 8 51 26
      (route_sound small_realized leaf_13_24_26_0)
      (route_sound small_realized leaf_13_24_26_1)
      (route_sound small_realized leaf_13_24_26_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_13_24_26

theorem cell_14_15_25 : GridSpan 14 15 25 101 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 14 11 14 11 4 74 12 15 32 42 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 11 3 1 11 1 3 32 0 10
      (route_sound small_realized leaf_14_15_25_3)
      (route_sound small_realized leaf_14_15_25_4)
      (route_sound small_realized leaf_14_15_25_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 14 3 1 14 1 0 42 0 10
      (route_sound small_realized leaf_14_15_25_6)
      (route_sound small_realized leaf_14_15_25_7)
      (route_sound small_realized leaf_14_15_25_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 13 11 14 11 32 42 7 4 14
      (route_sound small_realized leaf_14_15_25_0)
      (route_sound small_realized leaf_14_15_25_1)
      (route_sound small_realized leaf_14_15_25_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_15_25

theorem cell_14_23_24 : GridSpan 14 23 24 131 := by
  apply grid_of_realized
  refine single_assembly 14 9 14 11 13 60 27 44 25 35 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 9 10 3 18 7 30 25 8 6
      (route_sound small_realized leaf_14_23_24_3)
      (route_sound small_realized leaf_14_23_24_4)
      (route_sound small_realized leaf_14_23_24_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 14 5 8 14 3 10 35 29 13
      (route_sound small_realized leaf_14_23_24_6)
      (route_sound small_realized leaf_14_23_24_7)
      (route_sound small_realized leaf_14_23_24_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 13 11 12 11 21 39 8 40 21
      (route_sound small_realized leaf_14_23_24_0)
      (route_sound small_realized leaf_14_23_24_1)
      (route_sound small_realized leaf_14_23_24_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_23_24

theorem cell_14_28_38 : GridSpan 14 28 38 191 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 14 19 19 11 17 75 80 36 0 75 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 19 4 13 1 3 32 0 78 0
      (route_sound small_realized leaf_14_28_38_3)
      (route_sound small_realized leaf_14_28_38_4)
      (route_sound small_realized leaf_14_28_38_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 19 10 7 19 8 40 75 16 31
      (route_sound small_realized leaf_14_28_38_6)
      (route_sound small_realized leaf_14_28_38_7)
      (route_sound small_realized leaf_14_28_38_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 13 22 16 11 21 54 19 93 2
      (route_sound small_realized leaf_14_28_38_0)
      (route_sound small_realized leaf_14_28_38_1)
      (route_sound small_realized leaf_14_28_38_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_28_38

theorem cell_14_29_35 : GridSpan 14 29 35 187 := by
  apply grid_of_realized
  refine single_assembly 14 14 15 3 32 16 86 85 3 13 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 14 4 28 1 3 23 3 84 58
      (route_sound small_realized leaf_14_29_35_3)
      (route_sound small_realized leaf_14_29_35_4)
      (route_sound small_realized leaf_14_29_35_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 15 8 24 15 6 24 13 69 55
      (route_sound small_realized leaf_14_29_35_6)
      (route_sound small_realized leaf_14_29_35_7)
      (route_sound small_realized leaf_14_29_35_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 13 14 15 3 2 14 12 97 60
      (route_sound small_realized leaf_14_29_35_0)
      (route_sound small_realized leaf_14_29_35_1)
      (route_sound small_realized leaf_14_29_35_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_29_35

theorem cell_14_34_36 : GridSpan 14 34 36 209 := by
  apply grid_of_realized
  refine single_assembly 14 17 17 5 31 29 99 81 2 27 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 17 11 20 17 9 48 2 81 23
      (route_sound small_realized leaf_14_34_36_2)
      (route_sound small_realized leaf_14_34_36_3)
      (route_sound small_realized leaf_14_34_36_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 17 2 29 1 1 10 27 79 87
      (route_sound small_realized leaf_14_34_36_5)
      (route_sound small_realized leaf_14_34_36_6)
      (route_sound small_realized leaf_14_34_36_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 14 33 5 29 7 171
      (route_sound small_realized leaf_14_34_36_0)
      (route_sound small_realized leaf_14_34_36_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_34_36

theorem cell_14_49_53 : GridSpan 14 49 53 319 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 14 25 28 2 47 13 142 164 9 4 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 25 14 33 25 12 60 9 116 91
      (route_sound small_realized leaf_14_49_53_2)
      (route_sound small_realized leaf_14_49_53_3)
      (route_sound small_realized leaf_14_49_53_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 28 2 45 2 1 10 4 161 130
      (route_sound small_realized leaf_14_49_53_5)
      (route_sound small_realized leaf_14_49_53_6)
      (route_sound small_realized leaf_14_49_53_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 14 52 2 13 6 298
      (route_sound small_realized leaf_14_49_53_0)
      (route_sound small_realized leaf_14_49_53_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_49_53

theorem cell_14_55_61 : GridSpan 14 55 61 367 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 14 30 31 3 52 20 177 170 2 18 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 30 10 42 0 9 69 2 176 91
      (route_sound small_realized leaf_14_55_61_2)
      (route_sound small_realized leaf_14_55_61_3)
      (route_sound small_realized leaf_14_55_61_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 31 9 43 34 7 15 18 135 154
      (route_sound small_realized leaf_14_55_61_5)
      (route_sound small_realized leaf_14_55_61_6)
      (route_sound small_realized leaf_14_55_61_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 14 60 3 20 6 339
      (route_sound small_realized leaf_14_55_61_0)
      (route_sound small_realized leaf_14_55_61_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_55_61

theorem cell_14_61_69 : GridSpan 14 61 69 415 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 14 34 35 5 56 34 176 205 31 3 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 34 8 48 34 6 9 31 141 189
      (route_sound small_realized leaf_14_61_69_2)
      (route_sound small_realized leaf_14_61_69_3)
      (route_sound small_realized leaf_14_61_69_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 35 5 51 0 4 34 3 204 137
      (route_sound small_realized leaf_14_61_69_5)
      (route_sound small_realized leaf_14_61_69_6)
      (route_sound small_realized leaf_14_61_69_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 14 68 5 34 6 373
      (route_sound small_realized leaf_14_61_69_0)
      (route_sound small_realized leaf_14_61_69_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_61_69

theorem cell_14_64_73 : GridSpan 14 64 73 439 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 14 37 36 7 57 48 210 181 10 38 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 13 37 24 33 37 22 120 10 172 38
      (route_sound small_realized leaf_14_64_73_2)
      (route_sound small_realized leaf_14_64_73_3)
      (route_sound small_realized leaf_14_64_73_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 13 36 9 48 36 7 14 38 144 188
      (route_sound small_realized leaf_14_64_73_5)
      (route_sound small_realized leaf_14_64_73_6)
      (route_sound small_realized leaf_14_64_73_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 14 72 7 48 6 383
      (route_sound small_realized leaf_14_64_73_0)
      (route_sound small_realized leaf_14_64_73_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_14_64_73

theorem cell_15_26_28 : GridSpan 15 26 28 163 := by
  apply grid_of_realized
  refine single_assembly 15 13 13 11 17 64 58 41 17 47 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 14 13 4 13 0 3 31 17 57 6
      (route_sound small_realized leaf_15_26_28_3)
      (route_sound small_realized leaf_15_26_28_4)
      (route_sound small_realized leaf_15_26_28_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 14 13 4 13 0 3 27 47 40 27
      (route_sound small_realized leaf_15_26_28_6)
      (route_sound small_realized leaf_15_26_28_7)
      (route_sound small_realized leaf_15_26_28_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 14 16 10 11 32 32 12 63 22
      (route_sound small_realized leaf_15_26_28_0)
      (route_sound small_realized leaf_15_26_28_1)
      (route_sound small_realized leaf_15_26_28_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_15_26_28

theorem cell_15_52_56 : GridSpan 15 52 56 361 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 15 28 28 17 35 118 139 104 35 83 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 14 28 12 23 28 10 52 35 110 41
      (route_sound small_realized leaf_15_52_56_2)
      (route_sound small_realized leaf_15_52_56_3)
      (route_sound small_realized leaf_15_52_56_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 14 28 20 15 28 18 105 83 75 15
      (route_sound small_realized leaf_15_52_56_5)
      (route_sound small_realized leaf_15_52_56_6)
      (route_sound small_realized leaf_15_52_56_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 15 55 17 118 7 234
      (route_sound small_realized leaf_15_52_56_0)
      (route_sound small_realized leaf_15_52_56_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_15_52_56

theorem cell_16_22_34 : GridSpan 16 22 34 171 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 16 16 18 13 9 101 39 31 32 69 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 16 5 4 16 3 22 32 22 5
      (route_sound small_realized leaf_16_22_34_3)
      (route_sound small_realized leaf_16_22_34_4)
      (route_sound small_realized leaf_16_22_34_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 18 6 3 18 4 24 69 12 10
      (route_sound small_realized leaf_16_22_34_6)
      (route_sound small_realized leaf_16_22_34_7)
      (route_sound small_realized leaf_16_22_34_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 15 13 21 13 25 76 10 43 15
      (route_sound small_realized leaf_16_22_34_0)
      (route_sound small_realized leaf_16_22_34_1)
      (route_sound small_realized leaf_16_22_34_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_22_34

theorem cell_16_27_29 : GridSpan 16 27 29 179 := by
  apply grid_of_realized
  refine single_assembly 16 13 14 6 23 37 72 70 12 25 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 13 11 12 26 8 40 12 45 21
      (route_sound small_realized leaf_16_27_29_3)
      (route_sound small_realized leaf_16_27_29_4)
      (route_sound small_realized leaf_16_27_29_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 14 9 14 14 7 45 25 55 19
      (route_sound small_realized leaf_16_27_29_6)
      (route_sound small_realized leaf_16_27_29_7)
      (route_sound small_realized leaf_16_27_29_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 15 13 14 6 5 32 11 98 31
      (route_sound small_realized leaf_16_27_29_0)
      (route_sound small_realized leaf_16_27_29_1)
      (route_sound small_realized leaf_16_27_29_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_27_29

theorem cell_16_28_29 : GridSpan 16 28 29 183 := by
  apply grid_of_realized
  refine single_assembly 16 13 15 13 16 82 64 37 6 76 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 13 13 3 52 8 19 6 11 9
      (route_sound small_realized leaf_16_28_29_3)
      (route_sound small_realized leaf_16_28_29_4)
      (route_sound small_realized leaf_16_28_29_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 15 4 12 15 2 0 76 21 61
      (route_sound small_realized leaf_16_28_29_6)
      (route_sound small_realized leaf_16_28_29_7)
      (route_sound small_realized leaf_16_28_29_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 15 13 15 13 25 57 10 62 27
      (route_sound small_realized leaf_16_28_29_0)
      (route_sound small_realized leaf_16_28_29_1)
      (route_sound small_realized leaf_16_28_29_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_28_29

theorem cell_16_32_39 : GridSpan 16 32 39 235 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 16 20 19 3 29 22 108 105 13 9 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 20 7 22 20 5 28 13 87 71
      (route_sound small_realized leaf_16_32_39_3)
      (route_sound small_realized leaf_16_32_39_4)
      (route_sound small_realized leaf_16_32_39_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 19 4 25 2 3 31 9 102 73
      (route_sound small_realized leaf_16_32_39_6)
      (route_sound small_realized leaf_16_32_39_7)
      (route_sound small_realized leaf_16_32_39_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 15 19 20 3 5 17 16 118 77
      (route_sound small_realized leaf_16_32_39_0)
      (route_sound small_realized leaf_16_32_39_1)
      (route_sound small_realized leaf_16_32_39_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_32_39

theorem cell_16_42_50 : GridSpan 16 42 50 317 := by
  apply grid_of_realized
  refine single_assembly 16 21 21 3 47 19 154 144 3 16 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 21 5 42 21 3 2 3 132 138
      (route_sound small_realized leaf_16_42_50_3)
      (route_sound small_realized leaf_16_42_50_4)
      (route_sound small_realized leaf_16_42_50_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 21 12 35 21 10 53 16 122 90
      (route_sound small_realized leaf_16_42_50_6)
      (route_sound small_realized leaf_16_42_50_7)
      (route_sound small_realized leaf_16_42_50_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 15 22 20 3 5 14 19 163 114
      (route_sound small_realized leaf_16_42_50_0)
      (route_sound small_realized leaf_16_42_50_1)
      (route_sound small_realized leaf_16_42_50_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_42_50

theorem cell_16_43_58 : GridSpan 16 43 58 347 := by
  apply grid_of_realized
  apply realized_bc
  refine single_assembly 16 29 29 29 14 234 80 33 70 164 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 29 9 5 58 6 3 70 21 23
      (route_sound small_realized leaf_16_43_58_3)
      (route_sound small_realized leaf_16_43_58_4)
      (route_sound small_realized leaf_16_43_58_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 29 7 7 29 5 14 164 3 60
      (route_sound small_realized leaf_16_43_58_6)
      (route_sound small_realized leaf_16_43_58_7)
      (route_sound small_realized leaf_16_43_58_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 15 21 37 29 57 177 18 62 31
      (route_sound small_realized leaf_16_43_58_0)
      (route_sound small_realized leaf_16_43_58_1)
      (route_sound small_realized leaf_16_43_58_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_43_58

theorem cell_16_45_48 : GridSpan 16 45 48 323 := by
  apply grid_of_realized
  refine single_assembly 16 22 23 11 37 74 140 109 11 63 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 22 19 18 44 16 83 11 95 9
      (route_sound small_realized leaf_16_45_48_3)
      (route_sound small_realized leaf_16_45_48_4)
      (route_sound small_realized leaf_16_45_48_5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 23 26 11 69 22 86 63 39 31
      (route_sound small_realized leaf_16_45_48_6)
      (route_sound small_realized leaf_16_45_48_7)
      (route_sound small_realized leaf_16_45_48_8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine nested_ready 15 25 20 11 10 64 23 184 40
      (route_sound small_realized leaf_16_45_48_0)
      (route_sound small_realized leaf_16_45_48_1)
      (route_sound small_realized leaf_16_45_48_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_45_48

theorem cell_16_47_49 : GridSpan 16 47 49 335 := by
  apply grid_of_realized
  refine single_assembly 16 23 24 6 43 41 156 138 4 37 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 23 3 40 1 2 21 4 154 114
      (route_sound small_realized leaf_16_47_49_2)
      (route_sound small_realized leaf_16_47_49_3)
      (route_sound small_realized leaf_16_47_49_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 24 5 38 24 3 0 37 113 152
      (route_sound small_realized leaf_16_47_49_5)
      (route_sound small_realized leaf_16_47_49_6)
      (route_sound small_realized leaf_16_47_49_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 16 46 6 41 8 284
      (route_sound small_realized leaf_16_47_49_0)
      (route_sound small_realized leaf_16_47_49_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_47_49

theorem cell_16_59_64 : GridSpan 16 59 64 441 := by
  apply grid_of_realized
  refine single_assembly 16 29 30 9 55 62 205 174 7 55 0 0 rfl ?_ ?_ ?_
  · refine mark_ready 15 29 34 21 87 30 134 7 117 9
      (route_sound small_realized leaf_16_59_64_2)
      (route_sound small_realized leaf_16_59_64_3)
      (route_sound small_realized leaf_16_59_64_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine mark_ready 15 30 23 32 30 21 125 55 143 58
      (route_sound small_realized leaf_16_59_64_5)
      (route_sound small_realized leaf_16_59_64_6)
      (route_sound small_realized leaf_16_59_64_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  · refine low_ready 16 58 9 62 8 369
      (route_sound small_realized leaf_16_59_64_0)
      (route_sound small_realized leaf_16_59_64_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    all_goals simp
#print axioms cell_16_59_64

end RectangularH3.Split26.Pair39.WingA
