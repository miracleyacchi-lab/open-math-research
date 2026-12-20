import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow126 : Array Nat := #[1, 934, 423, 817, 888, 582, 33, 63, 433, 438, 751, 380, 600, 504, 542, 293, 96, 565, 718, 488, 473, 288, 790, 129, 819, 709, 189, 960, 236, 36, 338, 17, 183, 808, 108, 44, 679, 181, 392, 523, 126, 258, 484, 284, 677, 106, 661, 443, 31, 272, 976, 1, 43, 811, 27, 825, 851, 810, 410, 691, 457, 672, 5, 196, 575, 885, 219, 16, 601, 878, 480, 953, 260, 794, 174, 713, 303, 266, 98, 722, 85, 355, 250, 532, 207, 120, 56, 546, 950, 916, 278, 212, 244, 884, 665, 582, 286, 942, 239, 986, 28, 799, 849, 66, 537, 85, 126, 823, 608, 753, 568, 534, 451, 109, 696, 242, 329, 674, 909, 564, 753, 175, 776, 44, 84, 241, 584, 665, 843, 800, 332, 325, 185, 832, 188, 505, 866, 736, 478, 120, 109, 35, 427, 484, 24, 914, 909, 967, 177, 837, 222, 709, 102, 244, 282, 817, 919, 696, 272, 127, 800, 88, 57, 384, 381, 940, 13, 106, 486]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row126 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (126 : Fin 135) (i,j) =
        (pairPilotRow126.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row126
end RectangularH3.LowDeficit.BAND
