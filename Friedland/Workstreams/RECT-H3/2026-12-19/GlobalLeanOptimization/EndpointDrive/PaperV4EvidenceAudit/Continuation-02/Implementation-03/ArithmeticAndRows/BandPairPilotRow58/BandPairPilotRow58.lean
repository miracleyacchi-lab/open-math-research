import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow58 : Array Nat := #[1, 228, 900, 157, 316, 951, 137, 307, 530, 688, 735, 852, 52, 397, 715, 114, 780, 336, 181, 912, 799, 538, 706, 194, 229, 464, 736, 314, 496, 526, 506, 699, 941, 945, 606, 859, 136, 483, 939, 934, 53, 103, 333, 516, 314, 824, 182, 610, 868, 370, 676, 136, 870, 596, 16, 375, 472, 999, 128, 714, 996, 223, 753, 634, 844, 330, 574, 354, 351, 353, 31, 814, 410, 343, 15, 390, 658, 7, 607, 163, 431, 453, 102, 109, 421, 693, 848, 899, 167, 556, 285, 835, 688, 804, 934, 511, 2, 378, 59, 608, 359, 253, 75, 33, 412, 99, 497, 108, 31, 320, 949, 359, 416, 936, 120, 901, 235, 871, 824, 916, 532, 788, 941, 265, 12, 517, 911, 479, 477, 896, 220, 719, 236, 234, 908, 357, 879, 946, 565, 10, 260, 775, 341, 284, 176, 323, 192, 952, 681, 566, 414, 179, 655, 886, 817, 642, 563, 221, 182, 608, 324, 643, 447, 302, 735, 897, 115, 401, 15]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row58 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (58 : Fin 135) (i,j) =
        (pairPilotRow58.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row58
end RectangularH3.LowDeficit.BAND
