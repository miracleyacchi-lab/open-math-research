import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow109 : Array Nat := #[1, 36, 565, 207, 741, 734, 109, 593, 596, 189, 448, 470, 125, 388, 851, 267, 605, 952, 254, 923, 32, 187, 684, 276, 740, 68, 571, 376, 744, 144, 340, 379, 690, 588, 283, 965, 531, 985, 745, 410, 634, 589, 114, 101, 258, 294, 970, 182, 806, 42, 990, 800, 902, 184, 85, 49, 424, 164, 445, 116, 804, 966, 496, 160, 751, 556, 845, 341, 66, 324, 468, 64, 774, 424, 148, 874, 998, 888, 808, 836, 452, 771, 391, 789, 289, 878, 275, 353, 762, 376, 100, 949, 867, 406, 697, 945, 356, 523, 744, 564, 768, 363, 52, 572, 895, 941, 166, 618, 282, 71, 691, 1, 668, 652, 387, 906, 885, 387, 815, 711, 398, 211, 529, 814, 448, 600, 495, 837, 270, 952, 664, 697, 821, 224, 641, 29, 737, 242, 216, 380, 826, 299, 262, 91, 249, 965, 675, 837, 200, 838, 486, 759, 46, 408, 392, 276, 873, 149, 853, 100, 124, 67, 311, 72, 673, 530, 621, 656, 153]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row109 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (109 : Fin 135) (i,j) =
        (pairPilotRow109.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row109
end RectangularH3.LowDeficit.BAND
