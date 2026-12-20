import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow75 : Array Nat := #[1, 587, 279, 84, 179, 219, 301, 122, 97, 446, 205, 648, 969, 787, 856, 620, 523, 622, 823, 781, 159, 664, 879, 904, 431, 808, 287, 975, 362, 901, 923, 295, 622, 708, 596, 868, 313, 320, 628, 416, 14, 29, 638, 807, 294, 100, 302, 1001, 889, 524, 165, 513, 183, 467, 607, 237, 469, 726, 597, 128, 598, 898, 182, 531, 752, 166, 578, 909, 827, 453, 30, 525, 72, 967, 379, 733, 614, 423, 525, 430, 170, 713, 138, 958, 621, 483, 475, 62, 671, 167, 189, 933, 793, 994, 679, 522, 509, 331, 818, 700, 410, 564, 193, 13, 574, 941, 724, 793, 837, 590, 235, 407, 183, 727, 626, 640, 247, 152, 432, 30, 660, 974, 1000, 347, 382, 618, 189, 890, 623, 983, 485, 157, 109, 380, 41, 270, 689, 648, 631, 384, 543, 481, 780, 809, 653, 704, 353, 524, 596, 340, 825, 780, 601, 369, 561, 937, 838, 523, 723, 771, 670, 893, 997, 327, 566, 418, 260, 182, 786]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row75 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (75 : Fin 135) (i,j) =
        (pairPilotRow75.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row75
end RectangularH3.LowDeficit.BAND
