import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow55 : Array Nat := #[1, 780, 334, 958, 203, 867, 460, 126, 482, 745, 320, 295, 90, 751, 560, 602, 41, 94, 312, 382, 789, 760, 509, 178, 574, 996, 383, 76, 788, 647, 56, 100, 614, 835, 968, 797, 471, 986, 164, 343, 155, 545, 669, 8, 735, 376, 840, 859, 258, 788, 285, 600, 384, 856, 113, 596, 259, 967, 65, 961, 441, 533, 791, 272, 254, 582, 919, 660, 588, 93, 94, 335, 684, 22, 729, 584, 160, 921, 883, 602, 294, 372, 656, 739, 562, 268, 817, 976, 40, 163, 768, 304, 5, 636, 640, 163, 219, 598, 971, 223, 464, 416, 888, 117, 496, 433, 188, 938, 797, 198, 126, 947, 948, 226, 307, 15, 244, 780, 982, 198, 580, 936, 230, 605, 407, 612, 925, 377, 48, 579, 514, 347, 146, 20, 415, 669, 334, 188, 543, 519, 13, 280, 855, 501, 297, 849, 683, 803, 497, 408, 568, 331, 924, 898, 481, 694, 177, 836, 596, 54, 616, 91, 700, 104, 558, 695, 136, 756, 795]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row55 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (55 : Fin 135) (i,j) =
        (pairPilotRow55.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row55
end RectangularH3.LowDeficit.BAND
