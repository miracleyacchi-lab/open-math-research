import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow92 : Array Nat := #[1, 817, 237, 180, 942, 642, 6, 686, 648, 331, 115, 4, 434, 996, 478, 955, 687, 871, 735, 931, 163, 657, 742, 523, 957, 412, 256, 289, 132, 675, 1, 894, 527, 50, 412, 989, 179, 15, 114, 692, 324, 546, 453, 50, 304, 116, 482, 420, 9, 878, 750, 655, 205, 1000, 153, 576, 391, 440, 221, 379, 661, 252, 368, 820, 178, 197, 518, 275, 145, 927, 349, 173, 945, 522, 631, 457, 788, 742, 90, 882, 141, 56, 24, 267, 540, 191, 807, 529, 260, 360, 718, 621, 839, 872, 790, 771, 127, 699, 208, 826, 724, 785, 466, 111, 120, 167, 188, 411, 32, 356, 720, 591, 67, 369, 683, 480, 621, 546, 104, 250, 407, 751, 409, 249, 217, 658, 115, 232, 166, 858, 314, 252, 761, 16, 151, 797, 875, 487, 663, 7, 795, 247, 61, 894, 891, 997, 489, 642, 836, 319, 821, 146, 277, 901, 549, 540, 359, 693, 327, 44, 163, 426, 136, 78, 562, 776, 925, 427, 420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row92 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (92 : Fin 135) (i,j) =
        (pairPilotRow92.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row92
end RectangularH3.LowDeficit.BAND
