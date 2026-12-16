import MidAllMaskGate
import MidAllMaskData13_33_81
import MidAllMaskData14_38_93
import MidAllMaskData14_39_75
import MidAllMaskData15_51_116
import MidAllMaskData15_51_118
import MidAllMaskData16_39_98
import MidAllMaskData18_20_66
import MidAllMaskData18_58_140
import MidAllMaskData19_26_75
import MidAllMaskData22_23_68
import MidAllMaskData22_28_87
import MidAllMaskData22_32_95
import MidAllMaskData23_28_90

namespace RectangularH3.Packet.AllMask

theorem grid_13_33_81 : GridSpan 13 33 81 (expected 13 33 81) := by
  have h := grid_rot (by decide) (by decide) valid_13_33_81
  exact h
#print axioms grid_13_33_81

theorem grid_14_38_93 : GridSpan 14 38 93 (expected 14 38 93) := by
  have h := grid_rot (by decide) (by decide) valid_14_38_93
  exact h
#print axioms grid_14_38_93

theorem grid_14_39_75 : GridSpan 14 39 75 (expected 14 39 75) := by
  have h := grid_rot (by decide) (by decide) valid_14_39_75
  exact h
#print axioms grid_14_39_75

theorem grid_15_51_116 : GridSpan 15 51 116 (expected 15 51 116) := by
  have h := grid_rot (by decide) (by decide) valid_15_51_116
  exact h
#print axioms grid_15_51_116

theorem grid_15_51_118 : GridSpan 15 51 118 (expected 15 51 118) := by
  have h := grid_rot (by decide) (by decide) valid_15_51_118
  exact h
#print axioms grid_15_51_118

theorem grid_16_39_98 : GridSpan 16 39 98 (expected 16 39 98) := by
  have h := grid_rot (by decide) (by decide) valid_16_39_98
  exact h
#print axioms grid_16_39_98

theorem grid_18_20_66 : GridSpan 18 20 66 (expected 18 20 66) := by
  have h := grid_rot (by decide) (by decide) valid_18_20_66
  exact Boundary.Matching.swap_first h
#print axioms grid_18_20_66

theorem grid_18_58_140 : GridSpan 18 58 140 (expected 18 58 140) := by
  have h := grid_rot (by decide) (by decide) valid_18_58_140
  exact h
#print axioms grid_18_58_140

theorem grid_19_26_75 : GridSpan 19 26 75 (expected 19 26 75) := by
  have h := grid_rot (by decide) (by decide) valid_19_26_75
  exact h
#print axioms grid_19_26_75

theorem grid_22_23_68 : GridSpan 22 23 68 (expected 22 23 68) := by
  have h := grid_rot (by decide) (by decide) valid_22_23_68
  exact h
#print axioms grid_22_23_68

theorem grid_22_28_87 : GridSpan 22 28 87 (expected 22 28 87) := by
  have h := grid_rot (by decide) (by decide) valid_22_28_87
  exact h
#print axioms grid_22_28_87

theorem grid_22_32_95 : GridSpan 22 32 95 (expected 22 32 95) := by
  have h := grid_rot (by decide) (by decide) valid_22_32_95
  exact h
#print axioms grid_22_32_95

theorem grid_23_28_90 : GridSpan 23 28 90 (expected 23 28 90) := by
  have h := grid_rot (by decide) (by decide) valid_23_28_90
  exact h
#print axioms grid_23_28_90
end RectangularH3.Packet.AllMask
