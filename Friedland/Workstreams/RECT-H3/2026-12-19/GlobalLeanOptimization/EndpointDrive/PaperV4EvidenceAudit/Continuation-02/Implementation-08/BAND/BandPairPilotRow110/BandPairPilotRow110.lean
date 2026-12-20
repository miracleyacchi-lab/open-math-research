import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow110 : Array Nat := #[1, 860, 205, 248, 698, 701, 610, 684, 787, 931, 737, 501, 133, 381, 744, 412, 651, 571, 705, 340, 282, 174, 552, 295, 180, 223, 824, 322, 417, 534, 22, 476, 158, 594, 710, 304, 879, 143, 620, 558, 605, 373, 151, 10, 675, 347, 270, 231, 872, 583, 65, 557, 81, 39, 461, 917, 34, 277, 978, 918, 180, 745, 166, 221, 683, 279, 807, 691, 580, 5, 842, 678, 135, 620, 436, 796, 537, 783, 899, 246, 657, 972, 913, 583, 503, 435, 204, 508, 659, 385, 505, 346, 914, 300, 43, 357, 386, 179, 558, 881, 255, 734, 807, 613, 271, 990, 60, 614, 475, 279, 843, 717, 378, 51, 954, 565, 728, 393, 974, 854, 600, 875, 36, 597, 418, 537, 625, 58, 138, 810, 834, 850, 449, 996, 948, 423, 204, 371, 508, 533, 177, 108, 941, 649, 163, 866, 521, 970, 899, 362, 965, 209, 837, 47, 251, 552, 741, 581, 555, 130, 610, 815, 987, 326, 974, 724, 248, 938, 680]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row110 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (110 : Fin 135) (i,j) =
        (pairPilotRow110.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row110
end RectangularH3.LowDeficit.BAND
