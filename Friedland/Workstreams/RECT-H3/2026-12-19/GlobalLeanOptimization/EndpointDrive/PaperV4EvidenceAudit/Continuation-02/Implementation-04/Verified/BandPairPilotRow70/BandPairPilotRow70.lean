import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow70 : Array Nat := #[1, 65, 682, 347, 745, 305, 769, 827, 210, 414, 956, 322, 355, 517, 308, 453, 806, 736, 281, 27, 752, 607, 130, 851, 998, 906, 658, 392, 760, 292, 845, 908, 493, 315, 956, 991, 441, 995, 511, 314, 230, 240, 995, 851, 924, 315, 365, 355, 844, 511, 208, 480, 252, 236, 334, 670, 66, 176, 60, 550, 452, 401, 770, 424, 668, 23, 486, 551, 918, 991, 961, 534, 859, 794, 441, 799, 343, 93, 436, 88, 706, 951, 931, 801, 296, 359, 750, 902, 99, 141, 403, 326, 1, 352, 114, 710, 548, 462, 199, 857, 767, 884, 36, 704, 855, 80, 917, 39, 296, 453, 636, 785, 957, 820, 90, 862, 825, 181, 666, 344, 249, 648, 719, 956, 355, 677, 268, 497, 769, 688, 420, 57, 893, 444, 110, 966, 100, 244, 417, 332, 947, 34, 777, 817, 637, 226, 979, 238, 971, 675, 638, 40, 223, 86, 734, 452, 217, 988, 680, 633, 225, 600, 388, 866, 165, 37, 607, 253, 351]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row70 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (70 : Fin 135) (i,j) =
        (pairPilotRow70.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row70
end RectangularH3.LowDeficit.BAND
