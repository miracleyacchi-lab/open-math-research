import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow56 : Array Nat := #[1, 53, 551, 771, 802, 555, 199, 733, 3, 47, 818, 691, 603, 222, 667, 233, 641, 460, 112, 791, 277, 666, 344, 985, 34, 678, 869, 652, 553, 23, 728, 1002, 392, 298, 589, 483, 506, 124, 336, 387, 331, 338, 722, 611, 877, 329, 142, 152, 27, 749, 32, 282, 679, 672, 799, 847, 707, 488, 924, 270, 19, 634, 472, 4, 792, 13, 689, 100, 942, 336, 152, 569, 448, 39, 611, 544, 911, 776, 956, 218, 58, 506, 881, 855, 552, 502, 850, 536, 33, 710, 329, 657, 515, 785, 29, 216, 386, 582, 288, 962, 609, 638, 946, 643, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 355, 653, 868, 266, 172, 270, 15, 902, 56, 541, 807, 118, 157, 556, 207, 629, 860, 943, 835, 663, 921, 659, 907, 758, 776, 280, 605, 786, 385, 297, 890, 787, 324, 514, 806, 183, 480, 329, 566, 234, 294, 791, 812, 1003, 718, 152, 1001, 702, 908, 711, 254, 851]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row56 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (56 : Fin 135) (i,j) =
        (pairPilotRow56.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row56
end RectangularH3.LowDeficit.BAND
