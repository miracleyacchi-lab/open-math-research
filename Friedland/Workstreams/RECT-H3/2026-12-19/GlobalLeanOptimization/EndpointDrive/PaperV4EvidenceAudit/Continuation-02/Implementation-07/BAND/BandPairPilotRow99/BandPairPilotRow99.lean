import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow99 : Array Nat := #[1, 608, 711, 908, 293, 969, 493, 650, 167, 83, 286, 600, 243, 161, 15, 454, 892, 759, 623, 671, 723, 653, 246, 641, 745, 781, 616, 189, 70, 342, 886, 585, 988, 836, 963, 678, 610, 306, 356, 645, 668, 509, 440, 302, 434, 150, 515, 761, 58, 832, 553, 340, 314, 211, 265, 574, 183, 557, 425, 282, 979, 837, 3, 726, 627, 697, 1005, 148, 233, 403, 372, 561, 9, 364, 338, 569, 474, 868, 547, 615, 452, 248, 849, 318, 268, 382, 539, 1005, 47, 275, 742, 475, 226, 719, 457, 942, 171, 87, 1005, 623, 74, 644, 462, 399, 791, 644, 388, 829, 702, 648, 489, 569, 927, 68, 210, 370, 503, 847, 386, 853, 218, 966, 426, 854, 645, 189, 680, 82, 673, 994, 253, 456, 281, 681, 472, 979, 622, 992, 882, 819, 719, 450, 939, 1007, 802, 596, 202, 423, 80, 23, 718, 675, 843, 437, 818, 523, 215, 559, 506, 483, 437, 481, 50, 508, 590, 692, 950, 857, 786]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row99 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (99 : Fin 135) (i,j) =
        (pairPilotRow99.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row99
end RectangularH3.LowDeficit.BAND
