import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow119 : Array Nat := #[1, 113, 453, 542, 58, 2, 617, 701, 109, 414, 649, 652, 808, 553, 940, 277, 53, 795, 97, 159, 197, 746, 908, 702, 343, 846, 313, 54, 529, 134, 1001, 626, 402, 460, 820, 430, 328, 258, 654, 932, 380, 434, 644, 579, 855, 923, 509, 688, 410, 477, 246, 342, 584, 407, 194, 711, 575, 159, 115, 739, 89, 625, 641, 375, 669, 425, 602, 815, 298, 434, 850, 894, 270, 920, 384, 368, 634, 340, 114, 774, 183, 239, 558, 228, 717, 203, 318, 782, 329, 671, 293, 384, 5, 404, 274, 74, 768, 822, 790, 487, 563, 1002, 136, 509, 736, 430, 438, 357, 310, 463, 62, 337, 513, 995, 407, 597, 387, 183, 499, 161, 304, 524, 366, 912, 140, 776, 87, 714, 254, 550, 20, 242, 988, 750, 151, 40, 232, 903, 162, 208, 872, 932, 16, 687, 947, 439, 33, 495, 365, 99, 294, 217, 889, 894, 937, 146, 975, 194, 742, 743, 46, 941, 211, 382, 330, 50, 132, 30, 780]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row119 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (119 : Fin 135) (i,j) =
        (pairPilotRow119.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row119
end RectangularH3.LowDeficit.BAND
