import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow72 : Array Nat := #[1, 379, 162, 159, 304, 904, 109, 114, 54, 245, 917, 393, 311, 837, 397, 388, 904, 180, 907, 423, 572, 802, 238, 689, 7, 994, 188, 622, 186, 631, 648, 440, 312, 243, 62, 655, 866, 227, 955, 950, 846, 532, 709, 226, 141, 632, 337, 850, 680, 383, 20, 822, 575, 990, 322, 615, 243, 165, 117, 974, 780, 624, 577, 968, 232, 263, 795, 228, 448, 241, 637, 415, 721, 76, 868, 20, 441, 64, 11, 133, 773, 740, 317, 863, 190, 245, 594, 677, 1006, 287, 394, 357, 97, 321, 259, 565, 857, 571, 338, 107, 691, 453, 50, 37, 867, 668, 203, 629, 219, 784, 666, 965, 404, 525, 956, 698, 234, 916, 68, 69, 348, 989, 684, 962, 497, 23, 422, 484, 784, 338, 654, 661, 3, 59, 43, 951, 656, 899, 1, 808, 372, 736, 585, 227, 268, 450, 778, 396, 381, 527, 653, 150, 120, 305, 419, 976, 564, 857, 558, 884, 935, 311, 936, 729, 186, 956, 580, 681, 847]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row72 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (72 : Fin 135) (i,j) =
        (pairPilotRow72.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row72
end RectangularH3.LowDeficit.BAND
