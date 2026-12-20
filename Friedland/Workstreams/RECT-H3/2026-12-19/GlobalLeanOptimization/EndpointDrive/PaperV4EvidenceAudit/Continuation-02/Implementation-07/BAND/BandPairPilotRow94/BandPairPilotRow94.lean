import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow94 : Array Nat := #[1, 428, 53, 202, 454, 696, 919, 247, 398, 198, 459, 548, 127, 378, 344, 863, 681, 82, 748, 286, 538, 103, 178, 963, 299, 583, 785, 992, 236, 157, 213, 491, 989, 167, 649, 44, 102, 346, 813, 508, 489, 690, 707, 580, 418, 694, 360, 384, 693, 93, 909, 949, 989, 521, 958, 1005, 1, 206, 791, 105, 112, 76, 910, 139, 487, 144, 83, 569, 836, 800, 333, 157, 253, 808, 260, 511, 210, 126, 466, 675, 482, 295, 683, 447, 438, 76, 821, 449, 995, 91, 660, 837, 41, 974, 571, 614, 359, 345, 903, 156, 250, 763, 590, 354, 637, 206, 464, 531, 624, 401, 183, 944, 267, 1, 782, 971, 179, 148, 786, 781, 635, 598, 90, 806, 232, 382, 43, 329, 384, 634, 455, 3, 908, 91, 734, 863, 419, 386, 479, 289, 991, 117, 272, 163, 143, 567, 638, 345, 440, 465, 910, 298, 995, 151, 532, 521, 294, 716, 447, 866, 288, 806, 783, 979, 977, 699, 749, 681, 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row94 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (94 : Fin 135) (i,j) =
        (pairPilotRow94.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row94
end RectangularH3.LowDeficit.BAND
