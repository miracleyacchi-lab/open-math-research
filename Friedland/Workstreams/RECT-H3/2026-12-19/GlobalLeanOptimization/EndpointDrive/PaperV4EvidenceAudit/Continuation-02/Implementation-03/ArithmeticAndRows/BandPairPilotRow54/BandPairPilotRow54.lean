import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow54 : Array Nat := #[1, 875, 641, 251, 554, 947, 678, 836, 840, 718, 825, 416, 913, 902, 212, 25, 386, 253, 580, 102, 349, 930, 867, 517, 893, 182, 516, 477, 813, 364, 317, 296, 734, 533, 579, 185, 911, 748, 914, 594, 115, 361, 771, 142, 505, 141, 156, 514, 694, 685, 908, 489, 831, 645, 928, 727, 270, 946, 396, 524, 821, 339, 464, 618, 944, 756, 605, 276, 64, 89, 551, 1005, 382, 379, 975, 138, 697, 72, 660, 352, 289, 184, 382, 449, 493, 846, 459, 659, 649, 112, 207, 928, 764, 547, 858, 531, 986, 577, 896, 572, 364, 778, 610, 713, 641, 880, 218, 460, 955, 618, 728, 97, 643, 134, 109, 280, 13, 679, 833, 360, 917, 818, 280, 258, 586, 275, 175, 180, 953, 401, 316, 34, 756, 614, 507, 588, 340, 827, 73, 872, 378, 286, 943, 478, 524, 671, 916, 454, 634, 195, 44, 947, 144, 840, 75, 526, 188, 33, 437, 774, 225, 452, 330, 773, 516, 787, 723, 515, 114]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row54 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (54 : Fin 135) (i,j) =
        (pairPilotRow54.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row54
end RectangularH3.LowDeficit.BAND
