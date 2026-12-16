import MidAllMaskClipGate
import MidAllMaskClipData19_26_79
import MidAllMaskClipData21_23_78
import MidAllMaskClipData21_27_72
import MidAllMaskClipData21_27_77
import MidAllMaskClipData21_31_94
import MidAllMaskClipData24_26_90

namespace RectangularH3.Packet.AllMaskClip

theorem gridclip_19_26_79 : GridSpan 19 26 79 (expected 19 26 79) := by
  have h := grid_rot (by decide) (by decide) valid_19_26_79
  exact h
#print axioms gridclip_19_26_79

theorem gridclip_21_23_78 : GridSpan 21 23 78 (expected 21 23 78) := by
  have h := grid_rot (by decide) (by decide) valid_21_23_78
  exact h
#print axioms gridclip_21_23_78

theorem gridclip_21_27_72 : GridSpan 21 27 72 (expected 21 27 72) := by
  have h := grid_rot (by decide) (by decide) valid_21_27_72
  exact h
#print axioms gridclip_21_27_72

theorem gridclip_21_27_77 : GridSpan 21 27 77 (expected 21 27 77) := by
  have h := grid_rot (by decide) (by decide) valid_21_27_77
  exact h
#print axioms gridclip_21_27_77

theorem gridclip_21_31_94 : GridSpan 21 31 94 (expected 21 31 94) := by
  have h := grid_rot (by decide) (by decide) valid_21_31_94
  exact h
#print axioms gridclip_21_31_94

theorem gridclip_24_26_90 : GridSpan 24 26 90 (expected 24 26 90) := by
  have h := grid_rot (by decide) (by decide) valid_24_26_90
  exact Boundary.Matching.swap_first h
#print axioms gridclip_24_26_90
end RectangularH3.Packet.AllMaskClip
