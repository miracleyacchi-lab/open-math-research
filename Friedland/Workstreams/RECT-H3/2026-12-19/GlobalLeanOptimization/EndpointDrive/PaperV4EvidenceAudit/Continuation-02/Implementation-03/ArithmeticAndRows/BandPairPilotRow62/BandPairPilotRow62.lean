import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow62 : Array Nat := #[1, 415, 2, 773, 656, 327, 1007, 782, 201, 927, 920, 133, 269, 118, 538, 236, 404, 724, 244, 773, 457, 511, 414, 597, 559, 463, 9, 708, 18, 903, 859, 925, 991, 984, 800, 271, 208, 188, 403, 80, 912, 160, 291, 12, 935, 849, 2, 945, 503, 952, 550, 331, 160, 815, 320, 582, 24, 861, 689, 4, 881, 1006, 895, 91, 662, 60, 684, 120, 975, 9, 449, 889, 506, 961, 125, 714, 917, 1005, 507, 533, 5, 419, 631, 313, 1004, 946, 1007, 804, 282, 837, 168, 47, 334, 94, 7, 562, 234, 915, 430, 366, 182, 862, 197, 535, 813, 389, 617, 851, 576, 484, 392, 96, 964, 937, 291, 166, 753, 12, 944, 24, 195, 809, 897, 985, 303, 394, 25, 950, 587, 201, 766, 55, 523, 844, 14, 250, 486, 675, 598, 755, 438, 978, 218, 606, 249, 203, 262, 999, 398, 806, 671, 726, 758, 552, 887, 565, 213, 612, 426, 182, 486, 30, 583, 81, 435, 696, 214, 77, 793]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row62 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (62 : Fin 135) (i,j) =
        (pairPilotRow62.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row62
end RectangularH3.LowDeficit.BAND
