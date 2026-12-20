import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow134 : Array Nat := #[1, 484, 238, 489, 851, 785, 950, 806, 690, 29, 382, 418, 615, 45, 591, 620, 816, 962, 10, 372, 955, 780, 296, 37, 648, 432, 985, 492, 342, 372, 765, 331, 407, 836, 593, 313, 922, 58, 375, 463, 94, 213, 391, 503, 215, 935, 857, 626, 310, 291, 815, 207, 818, 384, 956, 438, 917, 406, 170, 431, 389, 515, 695, 882, 588, 627, 768, 903, 876, 825, 812, 340, 862, 778, 21, 381, 755, 167, 729, 695, 963, 304, 853, 162, 376, 336, 528, 961, 1003, 4, 339, 949, 221, 855, 930, 399, 323, 513, 72, 978, 278, 287, 145, 433, 376, 364, 696, 226, 123, 532, 14, 356, 127, 814, 354, 773, 179, 946, 787, 141, 472, 873, 995, 690, 681, 926, 191, 150, 909, 606, 139, 682, 794, 368, 236, 143, 880, 35, 55, 1004, 630, 589, 729, 478, 291, 756, 663, 151, 891, 50, 839, 886, 745, 976, 22, 351, 734, 88, 135, 731, 63, 51, 81, 330, 951, 97, 895, 76, 387]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row134 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (134 : Fin 135) (i,j) =
        (pairPilotRow134.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row134
end RectangularH3.LowDeficit.BAND
