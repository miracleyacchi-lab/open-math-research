import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow104 : Array Nat := #[1, 460, 211, 502, 326, 106, 436, 302, 64, 606, 169, 358, 767, 648, 425, 513, 398, 367, 76, 8, 959, 103, 187, 540, 923, 588, 708, 782, 56, 248, 756, 382, 943, 917, 916, 223, 590, 205, 194, 123, 76, 728, 197, 747, 930, 151, 822, 809, 881, 607, 647, 504, 144, 655, 114, 649, 530, 129, 226, 101, 135, 490, 120, 93, 467, 404, 184, 488, 1008, 534, 446, 578, 928, 631, 646, 673, 345, 105, 176, 240, 812, 569, 872, 494, 52, 684, 165, 711, 483, 450, 795, 192, 537, 152, 529, 34, 172, 974, 471, 180, 317, 160, 124, 959, 822, 754, 903, 972, 587, 358, 197, 30, 140, 695, 685, 657, 858, 566, 38, 364, 603, 878, 465, 580, 411, 909, 945, 808, 828, 252, 10, 564, 92, 984, 233, 51, 324, 1002, 640, 6, 681, 553, 607, 853, 888, 381, 390, 603, 617, 596, 311, 106, 310, 879, 656, 419, 596, 721, 640, 528, 568, 618, 543, 390, 811, 963, 833, 469, 55]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row104 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (104 : Fin 135) (i,j) =
        (pairPilotRow104.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row104
end RectangularH3.LowDeficit.BAND
