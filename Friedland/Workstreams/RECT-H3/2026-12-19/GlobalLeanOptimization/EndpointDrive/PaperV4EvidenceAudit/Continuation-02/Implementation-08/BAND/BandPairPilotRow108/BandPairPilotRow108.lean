import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow108 : Array Nat := #[1, 950, 64, 691, 215, 366, 148, 614, 896, 579, 688, 1004, 883, 192, 780, 180, 493, 920, 651, 164, 844, 502, 178, 926, 49, 24, 874, 902, 441, 552, 236, 31, 200, 857, 120, 537, 957, 675, 866, 244, 739, 481, 101, 1001, 512, 797, 484, 680, 16, 378, 798, 535, 53, 909, 365, 299, 296, 227, 781, 254, 65, 417, 140, 744, 385, 578, 204, 668, 843, 163, 667, 788, 733, 271, 683, 118, 137, 829, 843, 713, 475, 320, 634, 793, 657, 994, 596, 750, 818, 830, 736, 264, 568, 752, 804, 256, 769, 730, 656, 438, 497, 12, 698, 33, 587, 682, 235, 1008, 80, 934, 102, 205, 263, 849, 256, 92, 704, 360, 958, 842, 546, 716, 590, 812, 69, 689, 586, 475, 218, 45, 38, 785, 414, 24, 98, 791, 579, 125, 751, 813, 919, 819, 257, 739, 795, 882, 95, 472, 62, 400, 705, 240, 65, 905, 341, 723, 61, 437, 877, 782, 1007, 128, 956, 121, 170, 4, 599, 704, 386]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row108 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (108 : Fin 135) (i,j) =
        (pairPilotRow108.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row108
end RectangularH3.LowDeficit.BAND
