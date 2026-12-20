import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow101 : Array Nat := #[1, 293, 796, 15, 4, 613, 276, 812, 861, 487, 990, 865, 254, 872, 219, 929, 972, 461, 775, 530, 755, 96, 884, 585, 557, 517, 530, 913, 118, 887, 102, 1001, 984, 526, 262, 815, 20, 364, 423, 44, 784, 718, 660, 176, 738, 36, 413, 551, 239, 173, 727, 77, 115, 398, 730, 716, 460, 874, 461, 552, 133, 510, 842, 593, 958, 677, 597, 86, 65, 690, 302, 187, 828, 704, 765, 254, 385, 428, 538, 230, 432, 1007, 134, 860, 165, 968, 87, 675, 877, 221, 437, 270, 408, 3, 14, 71, 34, 863, 287, 400, 320, 924, 471, 977, 925, 613, 739, 758, 673, 976, 23, 404, 324, 461, 587, 997, 862, 511, 391, 129, 602, 26, 453, 785, 233, 47, 643, 381, 73, 642, 507, 228, 981, 542, 10, 19, 690, 12, 639, 713, 457, 649, 635, 932, 646, 257, 863, 701, 222, 946, 34, 297, 843, 454, 998, 622, 875, 89, 290, 8, 473, 596, 349, 164, 661, 327, 528, 125, 270]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row101 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (101 : Fin 135) (i,j) =
        (pairPilotRow101.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row101
end RectangularH3.LowDeficit.BAND
