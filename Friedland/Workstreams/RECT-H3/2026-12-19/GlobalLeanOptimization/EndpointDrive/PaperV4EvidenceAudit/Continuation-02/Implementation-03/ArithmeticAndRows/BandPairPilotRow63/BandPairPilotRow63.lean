import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow63 : Array Nat := #[1, 968, 94, 565, 233, 650, 817, 494, 820, 811, 546, 971, 234, 75, 961, 996, 1006, 322, 318, 735, 726, 960, 285, 590, 177, 397, 539, 99, 216, 826, 471, 227, 439, 899, 38, 232, 675, 707, 1, 414, 179, 574, 831, 607, 706, 223, 698, 456, 766, 28, 412, 12, 520, 878, 448, 181, 80, 994, 51, 594, 602, 967, 391, 420, 600, 377, 687, 123, 106, 58, 872, 264, 582, 386, 20, 6, 809, 435, 775, 513, 202, 978, 973, 259, 532, 439, 839, 927, 379, 820, 739, 183, 569, 49, 477, 261, 897, 179, 601, 728, 90, 27, 109, 444, 505, 484, 47, 787, 621, 325, 913, 247, 410, 910, 273, 990, 117, 727, 463, 735, 92, 888, 338, 667, 943, 830, 341, 405, 626, 606, 371, 933, 568, 752, 678, 1008, 407, 645, 511, 199, 766, 28, 40, 841, 834, 352, 935, 207, 781, 977, 755, 473, 976, 91, 330, 39, 974, 426, 746, 405, 926, 457, 666, 872, 561, 876, 61, 321, 891]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row63 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (63 : Fin 135) (i,j) =
        (pairPilotRow63.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row63
end RectangularH3.LowDeficit.BAND
