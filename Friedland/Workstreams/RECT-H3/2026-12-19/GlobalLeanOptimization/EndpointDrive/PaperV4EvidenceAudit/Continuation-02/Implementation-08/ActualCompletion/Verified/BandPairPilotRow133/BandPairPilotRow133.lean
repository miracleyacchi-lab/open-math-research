import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow133 : Array Nat := #[1, 806, 99, 366, 60, 190, 325, 978, 791, 709, 581, 54, 481, 760, 97, 574, 685, 195, 113, 804, 656, 805, 34, 627, 680, 302, 513, 797, 337, 84, 510, 606, 240, 241, 165, 477, 398, 459, 557, 793, 461, 814, 655, 157, 329, 430, 642, 674, 224, 629, 444, 31, 905, 932, 803, 278, 823, 420, 506, 197, 474, 930, 116, 438, 426, 579, 516, 817, 24, 434, 29, 501, 213, 912, 857, 402, 996, 15, 405, 523, 744, 916, 84, 266, 455, 562, 502, 589, 208, 681, 68, 809, 240, 380, 457, 108, 342, 585, 146, 213, 469, 844, 299, 664, 68, 322, 678, 672, 44, 812, 911, 919, 311, 789, 157, 645, 420, 11, 794, 80, 999, 660, 72, 548, 668, 629, 736, 337, 594, 246, 340, 601, 363, 333, 220, 24, 519, 559, 546, 918, 785, 198, 82, 884, 150, 742, 664, 572, 466, 744, 848, 7, 167, 23, 313, 415, 452, 63, 352, 965, 886, 115, 595, 114, 346, 615, 272, 192, 477]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row133 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (133 : Fin 135) (i,j) =
        (pairPilotRow133.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row133
end RectangularH3.LowDeficit.BAND
