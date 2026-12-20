import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow113 : Array Nat := #[1, 407, 988, 511, 821, 896, 794, 834, 988, 117, 554, 702, 159, 918, 296, 902, 922, 964, 193, 394, 790, 902, 452, 36, 694, 666, 314, 664, 469, 23, 499, 842, 93, 545, 469, 414, 408, 466, 485, 203, 892, 782, 815, 178, 268, 751, 799, 782, 544, 463, 237, 998, 422, 224, 219, 725, 375, 746, 80, 816, 219, 942, 709, 607, 504, 197, 468, 908, 776, 297, 946, 23, 840, 908, 851, 166, 61, 44, 921, 508, 839, 437, 400, 863, 758, 265, 839, 803, 689, 782, 134, 222, 553, 383, 434, 642, 139, 702, 501, 383, 749, 899, 458, 992, 428, 648, 93, 764, 256, 68, 808, 775, 93, 635, 1006, 783, 449, 781, 32, 752, 536, 486, 539, 588, 549, 752, 567, 822, 375, 72, 949, 805, 251, 619, 181, 726, 792, 410, 251, 43, 57, 258, 550, 391, 724, 870, 19, 149, 213, 691, 187, 870, 342, 688, 34, 620, 503, 903, 536, 747, 282, 674, 827, 767, 536, 329, 178, 965, 266]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row113 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (113 : Fin 135) (i,j) =
        (pairPilotRow113.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row113
end RectangularH3.LowDeficit.BAND
