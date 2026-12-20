import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow100 : Array Nat := #[1, 557, 520, 751, 712, 1003, 728, 452, 902, 74, 101, 353, 485, 863, 407, 764, 335, 984, 876, 666, 602, 487, 295, 389, 930, 829, 865, 512, 795, 828, 390, 864, 104, 497, 273, 443, 591, 627, 790, 202, 515, 104, 352, 546, 806, 751, 494, 584, 822, 222, 676, 97, 959, 402, 234, 792, 724, 300, 933, 607, 305, 336, 1004, 512, 975, 705, 184, 333, 739, 487, 815, 668, 825, 240, 711, 575, 651, 883, 850, 229, 58, 662, 809, 954, 283, 780, 869, 342, 85, 377, 578, 85, 931, 813, 268, 989, 499, 331, 78, 995, 236, 513, 744, 865, 169, 296, 97, 794, 257, 1004, 943, 713, 79, 398, 925, 126, 236, 114, 940, 758, 858, 448, 325, 254, 69, 919, 364, 415, 891, 804, 759, 1001, 161, 933, 593, 491, 629, 8, 516, 671, 984, 542, 839, 493, 153, 74, 949, 893, 69, 709, 856, 726, 158, 352, 481, 981, 996, 831, 303, 327, 834, 78, 626, 178, 382, 47, 705, 456, 758]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row100 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (100 : Fin 135) (i,j) =
        (pairPilotRow100.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row100
end RectangularH3.LowDeficit.BAND
