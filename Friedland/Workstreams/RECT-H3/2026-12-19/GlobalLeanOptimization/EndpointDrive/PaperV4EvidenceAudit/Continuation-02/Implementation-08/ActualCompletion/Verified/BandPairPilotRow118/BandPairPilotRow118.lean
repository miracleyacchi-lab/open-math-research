import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow118 : Array Nat := #[1, 888, 241, 792, 485, 275, 291, 443, 663, 449, 373, 823, 409, 374, 151, 333, 571, 779, 941, 871, 206, 757, 432, 260, 57, 607, 977, 845, 360, 890, 624, 281, 778, 959, 982, 767, 172, 907, 29, 399, 153, 304, 191, 796, 753, 74, 182, 179, 558, 504, 452, 742, 819, 792, 624, 870, 678, 218, 205, 586, 155, 455, 769, 25, 992, 796, 548, 126, 816, 622, 956, 575, 487, 41, 218, 262, 267, 666, 8, 41, 919, 282, 853, 182, 310, 517, 259, 565, 966, 530, 245, 1007, 242, 527, 434, 39, 459, 427, 123, 692, 111, 263, 372, 191, 978, 724, 601, 673, 100, 556, 60, 393, 636, 207, 545, 721, 438, 52, 771, 424, 824, 1004, 174, 1006, 838, 170, 141, 225, 418, 79, 692, 15, 287, 177, 632, 608, 581, 829, 710, 945, 821, 440, 508, 570, 651, 146, 417, 993, 355, 394, 260, 544, 653, 720, 934, 51, 539, 366, 747, 81, 84, 911, 454, 653, 171, 860, 256, 646, 489]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row118 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (118 : Fin 135) (i,j) =
        (pairPilotRow118.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row118
end RectangularH3.LowDeficit.BAND
