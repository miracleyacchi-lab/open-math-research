import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow121 : Array Nat := #[1, 317, 157, 756, 456, 461, 108, 570, 444, 804, 762, 160, 99, 700, 929, 928, 484, 356, 829, 934, 445, 28, 787, 648, 1, 688, 596, 249, 744, 562, 355, 308, 801, 696, 266, 918, 102, 514, 482, 944, 584, 894, 301, 630, 305, 43, 283, 401, 208, 920, 699, 628, 677, 701, 344, 249, 967, 316, 468, 452, 915, 457, 275, 357, 429, 529, 199, 315, 360, 73, 700, 628, 848, 788, 527, 507, 893, 912, 1, 317, 157, 756, 456, 461, 108, 570, 444, 804, 762, 160, 99, 96, 162, 946, 937, 389, 869, 278, 234, 246, 500, 504, 225, 423, 946, 209, 199, 804, 533, 218, 259, 414, 280, 807, 426, 10, 826, 624, 44, 95, 541, 6, 99, 798, 512, 590, 223, 249, 958, 227, 784, 314, 999, 421, 318, 202, 925, 902, 1000, 720, 80, 324, 932, 510, 230, 359, 122, 490, 13, 594, 108, 424, 386, 155, 880, 40, 495, 520, 22, 890, 713, 161, 992, 639, 827, 434, 833, 498, 573]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row121 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (121 : Fin 135) (i,j) =
        (pairPilotRow121.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row121
end RectangularH3.LowDeficit.BAND
