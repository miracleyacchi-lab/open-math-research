import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow71 : Array Nat := #[1, 895, 207, 607, 750, 221, 727, 309, 573, 141, 812, 269, 232, 772, 784, 382, 428, 843, 91, 240, 424, 414, 889, 275, 823, 511, 710, 789, 665, 127, 757, 515, 571, 437, 203, 219, 381, 289, 253, 455, 598, 348, 728, 208, 664, 842, 344, 393, 588, 166, 306, 624, 261, 516, 550, 14, 4, 168, 55, 938, 221, 477, 42, 588, 12, 141, 70, 935, 831, 814, 891, 598, 182, 73, 710, 475, 596, 424, 512, 154, 39, 12, 580, 144, 912, 804, 766, 553, 36, 504, 731, 884, 124, 359, 809, 87, 627, 944, 726, 14, 537, 409, 681, 261, 925, 495, 774, 471, 567, 607, 481, 278, 300, 264, 404, 611, 692, 996, 473, 336, 181, 340, 154, 639, 19, 623, 185, 543, 539, 11, 419, 666, 968, 65, 451, 780, 904, 319, 954, 557, 195, 712, 344, 542, 770, 195, 60, 882, 720, 524, 993, 803, 747, 180, 502, 628, 489, 758, 323, 177, 483, 106, 335, 760, 704, 337, 531, 371, 440]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row71 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (71 : Fin 135) (i,j) =
        (pairPilotRow71.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row71
end RectangularH3.LowDeficit.BAND
