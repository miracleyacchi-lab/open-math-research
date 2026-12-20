import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow116 : Array Nat := #[1, 1008, 384, 860, 192, 399, 143, 487, 865, 389, 78, 624, 544, 955, 54, 453, 983, 731, 652, 350, 945, 713, 183, 833, 610, 894, 954, 55, 69, 123, 539, 253, 207, 458, 857, 803, 755, 995, 350, 64, 945, 360, 554, 180, 311, 71, 898, 874, 680, 956, 585, 510, 146, 863, 569, 444, 789, 741, 698, 472, 165, 290, 289, 294, 722, 573, 436, 70, 388, 35, 593, 210, 567, 226, 917, 298, 366, 940, 146, 863, 569, 444, 789, 741, 698, 472, 165, 290, 289, 294, 722, 827, 182, 742, 884, 371, 30, 208, 158, 983, 841, 939, 449, 883, 76, 933, 932, 784, 466, 54, 778, 688, 155, 303, 883, 1, 984, 603, 406, 491, 963, 750, 455, 464, 42, 951, 479, 620, 924, 107, 499, 510, 915, 315, 962, 328, 727, 853, 792, 383, 580, 604, 35, 727, 282, 684, 649, 342, 490, 34, 899, 248, 283, 202, 607, 969, 672, 337, 753, 772, 881, 743, 241, 348, 96, 77, 957, 593, 310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row116 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (116 : Fin 135) (i,j) =
        (pairPilotRow116.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row116
end RectangularH3.LowDeficit.BAND
