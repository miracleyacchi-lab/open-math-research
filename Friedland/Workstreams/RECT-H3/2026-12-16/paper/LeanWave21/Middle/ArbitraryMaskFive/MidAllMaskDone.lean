import MidAllMaskGate
import MidAllMaskData13_33_81
import MidAllMaskData14_38_93
import MidAllMaskData14_39_75
import MidAllMaskData15_51_116
import MidAllMaskData15_51_118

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
end RectangularH3.Packet.AllMask
