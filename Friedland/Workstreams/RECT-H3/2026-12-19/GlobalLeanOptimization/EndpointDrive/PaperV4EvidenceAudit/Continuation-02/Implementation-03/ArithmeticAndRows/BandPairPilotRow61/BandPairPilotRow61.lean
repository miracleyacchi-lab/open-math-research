import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow61 : Array Nat := #[1, 953, 563, 534, 559, 147, 613, 96, 334, 363, 295, 454, 545, 189, 515, 462, 26, 715, 540, 831, 991, 568, 1004, 260, 41, 87, 147, 849, 23, 805, 444, 420, 310, 995, 666, 893, 987, 144, 404, 498, 364, 881, 565, 907, 558, 556, 385, 856, 163, 605, 76, 998, 690, 711, 5, 175, 272, 530, 199, 655, 408, 238, 741, 470, 702, 545, 759, 99, 438, 946, 404, 106, 861, 410, 71, 344, 225, 379, 174, 346, 89, 88, 402, 353, 717, 560, 603, 604, 880, 294, 993, 148, 793, 586, 330, 1003, 567, 923, 82, 1000, 247, 273, 598, 949, 235, 966, 126, 374, 195, 239, 777, 362, 797, 549, 713, 745, 941, 549, 535, 333, 556, 155, 992, 540, 236, 737, 514, 515, 23, 541, 255, 855, 287, 964, 276, 152, 929, 264, 414, 746, 559, 744, 742, 657, 541, 597, 715, 996, 724, 150, 514, 485, 367, 87, 623, 879, 233, 69, 9, 315, 86, 954, 560, 170, 129, 832, 123, 846, 860]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row61 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (61 : Fin 135) (i,j) =
        (pairPilotRow61.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row61
end RectangularH3.LowDeficit.BAND
