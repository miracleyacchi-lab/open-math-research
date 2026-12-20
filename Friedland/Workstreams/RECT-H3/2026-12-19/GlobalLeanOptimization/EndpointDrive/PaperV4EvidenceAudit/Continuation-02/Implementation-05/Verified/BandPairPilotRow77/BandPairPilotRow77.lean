import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow77 : Array Nat := #[1, 285, 739, 162, 943, 938, 185, 709, 930, 833, 550, 778, 818, 737, 173, 792, 332, 799, 141, 130, 880, 299, 449, 741, 274, 493, 437, 438, 63, 164, 419, 252, 125, 70, 792, 781, 208, 962, 280, 92, 995, 385, 778, 991, 531, 876, 652, 804, 961, 150, 946, 590, 840, 267, 225, 874, 55, 900, 14, 250, 234, 483, 887, 697, 1000, 802, 536, 395, 772, 545, 571, 47, 551, 209, 108, 167, 394, 186, 424, 769, 546, 76, 268, 166, 747, 943, 810, 42, 121, 938, 745, 412, 376, 759, 150, 51, 9, 545, 507, 749, 136, 584, 683, 10, 598, 918, 989, 12, 892, 929, 649, 202, 181, 697, 975, 95, 808, 601, 764, 179, 498, 694, 716, 195, 311, 953, 169, 607, 411, 235, 847, 244, 353, 999, 602, 403, 300, 168, 690, 260, 701, 89, 672, 563, 24, 349, 396, 175, 387, 228, 612, 928, 803, 896, 108, 430, 634, 79, 350, 799, 534, 391, 246, 501, 364, 415, 595, 860, 995]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row77 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (77 : Fin 135) (i,j) =
        (pairPilotRow77.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row77
end RectangularH3.LowDeficit.BAND
