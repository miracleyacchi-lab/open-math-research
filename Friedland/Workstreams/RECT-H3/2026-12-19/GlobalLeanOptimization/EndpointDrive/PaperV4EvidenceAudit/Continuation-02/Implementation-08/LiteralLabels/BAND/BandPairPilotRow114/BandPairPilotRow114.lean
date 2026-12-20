import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow114 : Array Nat := #[1, 190, 196, 457, 508, 227, 612, 248, 865, 98, 255, 771, 662, 1004, 59, 29, 742, 487, 883, 976, 778, 720, 519, 743, 181, 726, 756, 362, 862, 414, 628, 82, 550, 823, 108, 431, 61, 683, 8, 974, 413, 203, 149, 382, 127, 778, 401, 1004, 606, 156, 258, 37, 683, 618, 680, 350, 877, 664, 270, 881, 530, 340, 617, 904, 114, 968, 282, 36, 434, 361, 783, 133, 931, 859, 18, 644, 677, 101, 385, 502, 794, 379, 843, 621, 523, 634, 55, 397, 302, 189, 602, 662, 664, 600, 843, 299, 942, 535, 718, 527, 300, 307, 857, 338, 783, 447, 100, 645, 218, 157, 930, 456, 256, 50, 892, 311, 729, 232, 693, 67, 79, 812, 196, 724, 23, 898, 538, 638, 279, 216, 69, 1002, 407, 254, 746, 528, 859, 968, 154, 708, 442, 731, 273, 414, 967, 424, 515, 440, 141, 109, 763, 924, 212, 634, 350, 629, 907, 800, 188, 809, 652, 53, 134, 938, 562, 94, 224, 60, 79]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row114 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (114 : Fin 135) (i,j) =
        (pairPilotRow114.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row114
end RectangularH3.LowDeficit.BAND
