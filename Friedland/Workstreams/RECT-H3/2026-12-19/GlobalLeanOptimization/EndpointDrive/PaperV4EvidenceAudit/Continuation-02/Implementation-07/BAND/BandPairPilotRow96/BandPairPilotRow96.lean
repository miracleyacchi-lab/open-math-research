import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow96 : Array Nat := #[1, 435, 893, 743, 256, 324, 806, 507, 301, 692, 208, 475, 109, 768, 101, 713, 539, 862, 618, 491, 911, 107, 722, 322, 551, 974, 77, 198, 149, 707, 541, 732, 513, 697, 979, 816, 881, 251, 321, 379, 398, 432, 86, 160, 707, 756, 443, 62, 937, 130, 423, 951, 75, 337, 381, 230, 29, 84, 919, 692, 377, 441, 465, 310, 103, 123, 28, 867, 579, 209, 501, 256, 812, 699, 360, 359, 912, 290, 447, 717, 616, 160, 415, 541, 69, 613, 350, 570, 148, 435, 291, 328, 411, 294, 535, 221, 327, 10, 820, 855, 960, 621, 414, 437, 228, 298, 795, 901, 855, 215, 130, 570, 16, 372, 1, 337, 636, 501, 1000, 406, 931, 113, 884, 206, 748, 460, 605, 281, 860, 123, 696, 60, 993, 520, 592, 497, 981, 731, 633, 339, 481, 657, 189, 928, 80, 315, 357, 453, 999, 299, 302, 844, 452, 305, 876, 252, 553, 413, 428, 216, 308, 579, 749, 878, 977, 265, 1007, 335, 746]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row96 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (96 : Fin 135) (i,j) =
        (pairPilotRow96.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row96
end RectangularH3.LowDeficit.BAND
