import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow124 : Array Nat := #[1, 84, 388, 20, 442, 604, 844, 922, 118, 529, 256, 834, 942, 290, 144, 521, 755, 37, 603, 582, 1004, 923, 42, 583, 709, 750, 485, 380, 506, 619, 462, 330, 695, 183, 726, 279, 53, 890, 802, 541, 39, 36, 730, 998, 857, 536, 356, 271, 642, 263, 171, 77, 136, 325, 300, 702, 581, 415, 767, 276, 913, 305, 510, 416, 978, 927, 175, 472, 378, 80, 922, 413, 71, 414, 9, 197, 224, 449, 724, 276, 410, 354, 155, 399, 611, 579, 676, 585, 697, 434, 933, 331, 561, 285, 566, 1006, 142, 880, 464, 716, 542, 989, 597, 21, 342, 476, 517, 786, 823, 732, 74, 516, 1005, 307, 778, 690, 293, 480, 969, 584, 519, 270, 337, 511, 618, 136, 661, 791, 756, 128, 332, 645, 673, 586, 439, 746, 715, 377, 834, 62, 236, 422, 963, 91, 581, 1002, 811, 871, 478, 120, 155, 648, 716, 89, 219, 966, 291, 228, 909, 775, 479, 198, 417, 917, 32, 571, 839, 534, 683]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row124 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (124 : Fin 135) (i,j) =
        (pairPilotRow124.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row124
end RectangularH3.LowDeficit.BAND
