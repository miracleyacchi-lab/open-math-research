import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow132 : Array Nat := #[1, 794, 394, 237, 30, 350, 902, 297, 902, 219, 367, 191, 39, 708, 139, 468, 302, 51, 595, 928, 404, 928, 675, 523, 22, 369, 1007, 430, 221, 535, 949, 309, 214, 415, 214, 571, 275, 627, 931, 504, 612, 812, 386, 994, 834, 558, 356, 558, 395, 321, 409, 485, 337, 193, 599, 158, 20, 906, 265, 198, 265, 146, 581, 800, 26, 520, 199, 53, 142, 465, 380, 864, 63, 864, 872, 139, 438, 100, 354, 574, 234, 151, 530, 802, 464, 202, 464, 842, 766, 11, 689, 173, 138, 559, 641, 145, 10, 660, 931, 660, 554, 933, 755, 693, 341, 342, 157, 97, 140, 288, 846, 377, 846, 13, 31, 555, 182, 213, 619, 175, 31, 336, 893, 416, 703, 416, 233, 478, 323, 235, 227, 636, 646, 322, 756, 748, 936, 825, 936, 272, 571, 979, 781, 283, 704, 512, 477, 418, 168, 998, 304, 998, 428, 943, 576, 947, 789, 886, 94, 328, 463, 693, 333, 245, 333, 252, 989, 358, 501]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row132 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (132 : Fin 135) (i,j) =
        (pairPilotRow132.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row132
end RectangularH3.LowDeficit.BAND
