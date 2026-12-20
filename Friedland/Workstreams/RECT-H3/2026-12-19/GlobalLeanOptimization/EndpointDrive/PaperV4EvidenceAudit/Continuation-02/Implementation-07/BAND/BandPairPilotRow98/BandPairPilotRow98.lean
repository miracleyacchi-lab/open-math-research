import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow98 : Array Nat := #[1, 592, 372, 967, 337, 394, 22, 731, 735, 742, 459, 619, 503, 755, 982, 358, 578, 167, 824, 466, 991, 984, 215, 458, 178, 381, 187, 723, 952, 218, 461, 21, 78, 482, 221, 521, 68, 727, 224, 583, 58, 950, 739, 725, 659, 718, 375, 689, 734, 212, 664, 639, 141, 734, 993, 132, 94, 59, 75, 153, 717, 695, 143, 505, 293, 858, 409, 332, 288, 572, 37, 714, 609, 5, 966, 312, 368, 731, 648, 196, 914, 27, 432, 35, 130, 467, 32, 532, 786, 539, 37, 361, 813, 95, 982, 577, 974, 879, 542, 977, 477, 223, 470, 972, 753, 807, 623, 662, 502, 36, 422, 538, 523, 749, 549, 958, 384, 459, 307, 227, 902, 306, 235, 8, 541, 359, 545, 809, 592, 825, 61, 797, 494, 465, 377, 827, 333, 195, 439, 866, 756, 426, 413, 415, 493, 3, 732, 613, 52, 49, 665, 307, 185, 793, 599, 891, 425, 359, 696, 312, 956, 965, 269, 912, 594, 542, 338, 735, 876]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row98 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (98 : Fin 135) (i,j) =
        (pairPilotRow98.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row98
end RectangularH3.LowDeficit.BAND
