import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow102 : Array Nat := #[1, 520, 495, 579, 586, 147, 872, 614, 560, 902, 45, 39, 754, 415, 883, 598, 143, 21, 465, 658, 542, 330, 1000, 513, 41, 120, 833, 299, 663, 5, 791, 362, 905, 908, 322, 670, 152, 199, 484, 719, 550, 737, 593, 581, 757, 379, 533, 49, 760, 67, 798, 293, 268, 118, 481, 795, 653, 45, 617, 85, 748, 585, 961, 362, 272, 142, 183, 669, 489, 474, 694, 726, 414, 818, 950, 336, 493, 114, 488, 501, 409, 32, 421, 97, 747, 968, 850, 252, 771, 870, 676, 886, 616, 664, 422, 570, 81, 707, 153, 741, 44, 519, 248, 86, 628, 653, 88, 372, 732, 497, 738, 154, 548, 407, 8, 276, 291, 990, 210, 685, 98, 974, 234, 585, 442, 459, 15, 154, 268, 809, 498, 656, 314, 777, 227, 558, 386, 45, 396, 191, 212, 251, 144, 460, 67, 675, 973, 157, 17, 547, 929, 305, 221, 520, 787, 753, 823, 144, 758, 269, 985, 910, 257, 822, 776, 731, 711, 818, 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row102 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (102 : Fin 135) (i,j) =
        (pairPilotRow102.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row102
end RectangularH3.LowDeficit.BAND
