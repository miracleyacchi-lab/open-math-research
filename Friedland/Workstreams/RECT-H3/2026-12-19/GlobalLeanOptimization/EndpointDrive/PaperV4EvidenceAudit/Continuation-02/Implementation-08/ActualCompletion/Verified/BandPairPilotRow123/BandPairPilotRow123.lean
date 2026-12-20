import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow123 : Array Nat := #[1, 855, 788, 649, 426, 256, 443, 206, 263, 229, 983, 521, 712, 5, 239, 913, 218, 112, 271, 197, 21, 306, 136, 879, 587, 533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 406, 34, 75, 145, 417, 9, 256, 898, 833, 146, 543, 645, 498, 780, 960, 159, 711, 319, 907, 462, 249, 313, 27, 909, 762, 410, 805, 137, 688, 792, 879, 244, 438, 354, 834, 707, 259, 670, 48, 89, 420, 511, 248, 581, 586, 76, 172, 200, 201, 713, 964, 810, 614, 290, 521, 940, 233, 789, 581, 359, 42, 355, 180, 41, 271, 522, 332, 673, 763, 392, 444, 185, 578, 62, 476, 554, 541, 352, 754, 928, 860, 990, 342, 305, 43, 947, 538, 127, 576, 333, 60, 575, 242, 59, 854, 772, 895, 457, 397, 884, 505, 185, 911, 755, 121, 537, 502, 836, 87, 706, 126, 710, 544, 466, 890, 483, 387, 959, 637, 960, 847, 898, 317, 48, 799, 976, 658, 291, 184, 724]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row123 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (123 : Fin 135) (i,j) =
        (pairPilotRow123.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row123
end RectangularH3.LowDeficit.BAND
