import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow131 : Array Nat := #[1, 152, 191, 987, 936, 610, 809, 268, 490, 279, 851, 377, 33, 555, 613, 60, 907, 854, 535, 999, 417, 529, 468, 93, 372, 153, 352, 27, 638, 328, 538, 812, 230, 499, 950, 335, 888, 525, 517, 124, 686, 477, 299, 29, 974, 425, 944, 220, 290, 588, 334, 56, 269, 528, 929, 136, 543, 632, 686, 453, 640, 385, 885, 513, 805, 178, 822, 701, 120, 123, 617, 724, 281, 446, 221, 128, 512, 829, 763, 950, 437, 367, 805, 281, 768, 666, 540, 987, 526, 86, 963, 133, 36, 178, 101, 381, 410, 643, 329, 594, 783, 175, 700, 353, 542, 655, 604, 184, 794, 677, 572, 969, 213, 877, 129, 516, 733, 167, 159, 618, 362, 926, 970, 906, 360, 101, 179, 857, 401, 466, 375, 496, 995, 831, 877, 716, 675, 609, 112, 698, 281, 115, 267, 872, 365, 67, 996, 920, 177, 157, 617, 473, 119, 457, 819, 524, 50, 537, 469, 918, 386, 230, 90, 283, 284, 833, 172, 688, 641]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row131 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (131 : Fin 135) (i,j) =
        (pairPilotRow131.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row131
end RectangularH3.LowDeficit.BAND
