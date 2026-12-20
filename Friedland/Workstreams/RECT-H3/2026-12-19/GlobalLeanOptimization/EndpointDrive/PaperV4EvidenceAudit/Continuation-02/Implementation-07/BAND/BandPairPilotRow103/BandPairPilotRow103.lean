import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow103 : Array Nat := #[1, 38, 795, 788, 986, 521, 243, 727, 890, 4, 138, 36, 475, 98, 697, 217, 540, 773, 608, 607, 616, 446, 392, 407, 501, 136, 315, 871, 193, 6, 827, 657, 870, 971, 857, 251, 83, 241, 293, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 752, 324, 512, 293, 866, 300, 107, 835, 313, 990, 858, 838, 14, 262, 875, 436, 620, 28, 287, 99, 782, 101, 39, 841, 351, 343, 576, 699, 843, 847, 878, 423, 726, 17, 68, 286, 786, 556, 161, 9, 342, 92, 29, 802, 653, 169, 489, 947, 36, 233, 324, 239, 193, 271, 67, 734, 606, 662, 485, 60, 240, 772, 400, 894, 865, 688, 919, 82, 311, 320, 253, 699, 721, 866, 734, 98, 552, 893, 90, 393, 920, 290, 957, 476, 681, 854, 389, 360, 312, 213, 372, 343, 926, 255, 881, 183, 110, 611, 138, 552, 363, 920, 240, 476, 996, 515, 764, 855, 299, 290, 877, 639, 538, 957, 224, 541, 888]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row103 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (103 : Fin 135) (i,j) =
        (pairPilotRow103.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row103
end RectangularH3.LowDeficit.BAND
