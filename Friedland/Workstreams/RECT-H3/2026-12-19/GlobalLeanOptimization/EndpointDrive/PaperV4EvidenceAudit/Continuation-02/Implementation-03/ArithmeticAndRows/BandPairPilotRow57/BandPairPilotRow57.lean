import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow57 : Array Nat := #[1, 462, 639, 113, 491, 649, 979, 972, 70, 785, 221, 6, 500, 377, 626, 761, 223, 460, 495, 798, 177, 156, 308, 579, 244, 826, 604, 564, 518, 649, 927, 504, 42, 859, 911, 919, 296, 597, 309, 773, 949, 546, 575, 159, 204, 17, 660, 633, 396, 312, 602, 53, 595, 442, 821, 641, 544, 717, 312, 183, 281, 917, 325, 543, 854, 255, 766, 496, 563, 89, 19, 422, 655, 697, 393, 860, 521, 366, 745, 121, 816, 438, 537, 194, 857, 687, 691, 614, 178, 434, 179, 576, 745, 788, 512, 296, 494, 882, 886, 969, 128, 162, 429, 435, 271, 86, 630, 353, 882, 313, 951, 63, 808, 845, 360, 617, 294, 339, 223, 695, 974, 973, 49, 929, 574, 523, 748, 253, 16, 997, 206, 326, 464, 71, 246, 506, 883, 450, 294, 270, 121, 227, 82, 464, 460, 859, 973, 799, 454, 206, 994, 192, 1000, 635, 766, 939, 730, 254, 312, 761, 235, 549, 298, 233, 650, 947, 899, 344, 751]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row57 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (57 : Fin 135) (i,j) =
        (pairPilotRow57.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row57
end RectangularH3.LowDeficit.BAND
