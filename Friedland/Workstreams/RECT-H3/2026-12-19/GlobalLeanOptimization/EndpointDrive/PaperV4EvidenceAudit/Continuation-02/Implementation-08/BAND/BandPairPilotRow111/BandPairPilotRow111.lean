import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow111 : Array Nat := #[1, 610, 240, 54, 604, 187, 856, 374, 22, 520, 469, 552, 13, 693, 968, 844, 89, 846, 439, 925, 878, 111, 147, 119, 125, 937, 772, 726, 633, 319, 130, 77, 946, 154, 840, 867, 846, 346, 955, 561, 159, 443, 24, 829, 980, 941, 951, 234, 119, 769, 918, 230, 770, 515, 153, 211, 940, 712, 243, 415, 796, 836, 917, 251, 929, 543, 278, 159, 61, 47, 641, 668, 273, 847, 849, 399, 63, 1005, 1, 610, 240, 54, 604, 187, 856, 374, 22, 520, 469, 552, 13, 748, 212, 927, 32, 769, 634, 582, 259, 312, 495, 689, 215, 643, 518, 163, 213, 729, 82, 2, 457, 4, 297, 966, 782, 389, 680, 222, 214, 812, 889, 900, 145, 340, 290, 848, 414, 191, 455, 868, 509, 727, 71, 243, 700, 337, 825, 674, 99, 322, 597, 466, 563, 922, 407, 309, 347, 929, 884, 194, 759, 104, 165, 566, 408, 887, 865, 952, 755, 296, 807, 315, 843, 630, 868, 795, 67, 223, 146]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row111 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (111 : Fin 135) (i,j) =
        (pairPilotRow111.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row111
end RectangularH3.LowDeficit.BAND
