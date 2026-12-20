import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow67 : Array Nat := #[1, 302, 454, 948, 851, 985, 956, 346, 513, 332, 135, 20, 606, 288, 202, 591, 594, 910, 151, 880, 766, 430, 770, 538, 715, 980, 235, 340, 745, 800, 203, 414, 662, 590, 484, 327, 446, 664, 141, 484, 872, 783, 746, 212, 492, 582, 979, 78, 257, 764, 599, 694, 101, 232, 449, 902, 186, 603, 701, 640, 354, 235, 518, 2, 666, 618, 980, 70, 644, 229, 303, 543, 929, 208, 349, 692, 252, 169, 298, 195, 86, 993, 339, 920, 350, 190, 515, 54, 879, 915, 986, 792, 51, 364, 120, 989, 163, 402, 593, 678, 604, 975, 705, 677, 429, 406, 29, 65, 830, 803, 470, 111, 115, 159, 402, 508, 661, 718, 910, 65, 598, 573, 930, 288, 214, 49, 252, 66, 234, 229, 904, 578, 762, 351, 446, 502, 520, 1003, 621, 455, 960, 927, 946, 574, 809, 274, 301, 118, 350, 857, 840, 843, 876, 806, 381, 748, 245, 333, 240, 190, 641, 174, 132, 14, 569, 620, 787, 864, 147]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row67 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (67 : Fin 135) (i,j) =
        (pairPilotRow67.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row67
end RectangularH3.LowDeficit.BAND
