import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow66 : Array Nat := #[1, 498, 975, 577, 109, 851, 107, 163, 35, 10, 378, 155, 813, 364, 661, 741, 156, 325, 1, 606, 810, 632, 613, 368, 925, 295, 781, 473, 689, 623, 373, 709, 829, 169, 92, 747, 590, 984, 292, 564, 370, 1004, 530, 936, 689, 817, 113, 569, 595, 293, 646, 446, 645, 348, 268, 853, 684, 1008, 403, 199, 377, 396, 641, 84, 714, 752, 157, 666, 34, 239, 246, 753, 487, 86, 457, 727, 525, 931, 692, 547, 688, 729, 762, 645, 387, 797, 4, 866, 245, 306, 583, 21, 368, 295, 9, 271, 718, 229, 396, 735, 210, 875, 228, 929, 128, 177, 693, 199, 835, 965, 579, 684, 444, 271, 961, 669, 137, 385, 20, 27, 165, 596, 719, 835, 197, 358, 823, 234, 144, 215, 154, 8, 818, 66, 642, 893, 334, 886, 345, 531, 699, 663, 86, 284, 172, 434, 410, 686, 533, 118, 887, 859, 822, 398, 633, 840, 221, 77, 558, 383, 882, 397, 440, 708, 672, 192, 800, 958, 71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row66 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (66 : Fin 135) (i,j) =
        (pairPilotRow66.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row66
end RectangularH3.LowDeficit.BAND
