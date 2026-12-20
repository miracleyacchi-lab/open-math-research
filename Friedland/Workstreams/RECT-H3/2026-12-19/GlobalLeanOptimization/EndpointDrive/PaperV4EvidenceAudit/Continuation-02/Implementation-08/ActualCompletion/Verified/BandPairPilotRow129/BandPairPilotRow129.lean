import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow129 : Array Nat := #[1, 634, 958, 560, 727, 48, 537, 684, 337, 964, 703, 385, 859, 673, 884, 992, 523, 915, 16, 179, 228, 785, 994, 907, 801, 959, 907, 917, 157, 393, 512, 149, 721, 862, 941, 554, 942, 81, 165, 87, 672, 608, 288, 691, 140, 305, 986, 58, 121, 621, 198, 67, 6, 777, 703, 333, 326, 288, 195, 68, 4, 739, 182, 292, 109, 305, 651, 589, 279, 764, 514, 327, 766, 876, 401, 507, 381, 664, 24, 81, 794, 323, 295, 143, 780, 272, 16, 938, 728, 159, 436, 693, 447, 981, 624, 320, 976, 829, 791, 462, 94, 841, 429, 986, 797, 798, 722, 342, 253, 923, 173, 288, 195, 459, 296, 109, 521, 596, 498, 883, 790, 431, 356, 199, 28, 61, 423, 253, 417, 401, 792, 655, 977, 569, 654, 683, 515, 904, 528, 684, 817, 202, 262, 59, 73, 18, 752, 515, 814, 404, 1005, 712, 372, 108, 517, 231, 827, 647, 201, 998, 874, 345, 139, 628, 215, 118, 197, 560, 57]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row129 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (129 : Fin 135) (i,j) =
        (pairPilotRow129.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row129
end RectangularH3.LowDeficit.BAND
