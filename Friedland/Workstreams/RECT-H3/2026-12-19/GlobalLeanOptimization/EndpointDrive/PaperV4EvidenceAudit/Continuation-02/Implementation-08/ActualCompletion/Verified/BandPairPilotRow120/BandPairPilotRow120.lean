import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow120 : Array Nat := #[1, 650, 202, 553, 343, 161, 338, 346, 858, 619, 299, 612, 793, 209, 644, 849, 551, 48, 352, 12, 675, 729, 219, 942, 774, 261, 405, 910, 81, 976, 682, 629, 675, 888, 394, 463, 15, 655, 303, 181, 606, 238, 202, 534, 889, 638, 68, 921, 40, 642, 791, 255, 1, 650, 202, 553, 343, 161, 338, 346, 858, 619, 299, 612, 793, 459, 695, 899, 568, 33, 242, 765, 401, 312, 592, 17, 406, 747, 97, 492, 423, 164, 983, 482, 498, 265, 488, 512, 751, 842, 237, 187, 470, 441, 493, 574, 846, 648, 126, 15, 727, 418, 427, 977, 496, 529, 301, 849, 616, 145, 154, 86, 779, 288, 990, 852, 827, 905, 3, 181, 1, 652, 409, 163, 340, 569, 200, 183, 928, 266, 765, 822, 153, 274, 55, 67, 266, 332, 520, 314, 701, 4, 236, 734, 852, 954, 284, 521, 121, 887, 705, 156, 296, 513, 203, 878, 179, 315, 843, 105, 857, 567, 971, 385, 214, 820, 44, 576, 687]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row120 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (120 : Fin 135) (i,j) =
        (pairPilotRow120.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row120
end RectangularH3.LowDeficit.BAND
