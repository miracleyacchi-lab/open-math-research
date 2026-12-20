import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow127 : Array Nat := #[1, 143, 175, 945, 860, 486, 102, 876, 180, 605, 936, 20, 733, 969, 334, 63, 542, 915, 740, 965, 275, 872, 16, 902, 209, 950, 393, 704, 163, 73, 974, 297, 735, 199, 110, 650, 572, 797, 504, 589, 480, 157, 646, 22, 707, 547, 365, 75, 168, 390, 681, 894, 247, 6, 847, 336, 530, 980, 978, 446, 64, 103, 131, 904, 440, 48, 810, 328, 964, 920, 121, 860, 679, 568, 788, 532, 960, 878, 888, 859, 14, 681, 876, 725, 775, 958, 418, 452, 761, 607, 99, 293, 530, 825, 419, 739, 129, 625, 382, 272, 690, 809, 815, 861, 98, 897, 1006, 791, 533, 205, 915, 83, 487, 768, 918, 951, 195, 151, 404, 191, 426, 708, 738, 267, 97, 946, 545, 76, 1002, 702, 202, 634, 35, 189, 172, 299, 424, 377, 36, 121, 389, 4, 752, 464, 767, 480, 574, 485, 497, 914, 846, 782, 218, 434, 199, 79, 271, 411, 2, 818, 990, 536, 399, 281, 348, 497, 397, 375, 879]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row127 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (127 : Fin 135) (i,j) =
        (pairPilotRow127.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row127
end RectangularH3.LowDeficit.BAND
