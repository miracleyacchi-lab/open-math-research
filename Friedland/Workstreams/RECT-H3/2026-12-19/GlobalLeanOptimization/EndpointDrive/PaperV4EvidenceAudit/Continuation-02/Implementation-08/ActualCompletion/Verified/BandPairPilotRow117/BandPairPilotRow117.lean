import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow117 : Array Nat := #[1, 380, 509, 774, 309, 152, 200, 993, 670, 47, 459, 226, 548, 344, 559, 539, 889, 351, 829, 188, 550, 428, 24, 492, 51, 838, 475, 898, 624, 374, 470, 561, 154, 472, 415, 127, 81, 396, 987, 683, 227, 551, 935, 166, 898, 385, 171, 533, 822, 707, 990, 954, 6, 262, 27, 608, 845, 912, 191, 913, 993, 282, 736, 347, 261, 667, 201, 479, 659, 267, 484, 212, 427, 912, 70, 426, 401, 258, 635, 149, 335, 107, 469, 665, 875, 939, 661, 584, 873, 232, 884, 31, 681, 644, 787, 498, 676, 146, 513, 590, 448, 103, 952, 844, 868, 906, 879, 847, 827, 766, 52, 238, 376, 436, 866, 422, 425, 883, 552, 442, 349, 417, 19, 25, 1007, 336, 132, 688, 785, 573, 289, 848, 796, 697, 509, 541, 287, 421, 911, 466, 472, 738, 968, 160, 260, 720, 742, 1008, 104, 721, 467, 246, 457, 792, 845, 906, 255, 36, 643, 615, 93, 418, 550, 965, 329, 886, 1, 117, 498]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row117 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (117 : Fin 135) (i,j) =
        (pairPilotRow117.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row117
end RectangularH3.LowDeficit.BAND
