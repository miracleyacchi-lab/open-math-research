import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow125 : Array Nat := #[1, 386, 344, 485, 623, 720, 403, 570, 392, 602, 481, 367, 22, 720, 445, 475, 86, 564, 783, 577, 746, 729, 579, 233, 891, 705, 230, 997, 418, 560, 12, 124, 871, 939, 359, 227, 649, 663, 15, 413, 1005, 812, 523, 4, 714, 963, 313, 456, 412, 889, 221, 5, 461, 362, 171, 596, 647, 968, 127, 430, 101, 47, 770, 684, 52, 66, 251, 506, 731, 758, 97, 364, 287, 647, 381, 467, 6, 443, 963, 406, 320, 897, 603, 177, 633, 14, 130, 560, 72, 271, 1006, 379, 998, 215, 177, 11, 450, 378, 104, 245, 124, 679, 860, 266, 129, 353, 989, 7, 656, 52, 528, 882, 118, 974, 500, 929, 820, 243, 970, 854, 811, 39, 403, 56, 277, 410, 990, 848, 389, 301, 895, 392, 135, 205, 617, 658, 472, 605, 717, 993, 661, 540, 519, 797, 906, 729, 98, 103, 728, 329, 240, 643, 519, 946, 898, 381, 395, 111, 674, 874, 898, 871, 772, 143, 463, 675, 303, 678, 618]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row125 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (125 : Fin 135) (i,j) =
        (pairPilotRow125.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row125
end RectangularH3.LowDeficit.BAND
