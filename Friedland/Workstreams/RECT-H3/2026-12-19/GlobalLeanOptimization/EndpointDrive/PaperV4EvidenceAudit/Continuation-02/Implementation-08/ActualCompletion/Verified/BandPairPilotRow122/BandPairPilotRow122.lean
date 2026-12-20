import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow122 : Array Nat := #[1, 574, 203, 236, 711, 328, 508, 79, 296, 445, 631, 907, 316, 319, 477, 181, 618, 793, 705, 612, 985, 587, 695, 498, 759, 913, 192, 227, 634, 916, 297, 418, 672, 33, 328, 684, 72, 596, 132, 195, 940, 234, 615, 412, 393, 178, 270, 207, 1, 956, 290, 71, 655, 622, 786, 203, 556, 932, 779, 286, 152, 883, 624, 793, 135, 864, 517, 835, 86, 832, 872, 1006, 653, 467, 51, 324, 664, 594, 240, 536, 288, 136, 119, 18, 840, 798, 410, 855, 90, 745, 165, 338, 284, 2, 57, 176, 883, 174, 468, 157, 69, 379, 839, 863, 518, 686, 218, 159, 13, 392, 804, 562, 969, 458, 951, 641, 230, 715, 756, 858, 237, 838, 432, 989, 990, 759, 340, 142, 727, 933, 224, 433, 67, 396, 851, 824, 784, 543, 719, 798, 84, 359, 154, 62, 273, 478, 506, 695, 156, 217, 862, 190, 347, 780, 739, 421, 298, 531, 963, 707, 997, 880, 34, 335, 425, 431, 364, 883, 331]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row122 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (122 : Fin 135) (i,j) =
        (pairPilotRow122.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row122
end RectangularH3.LowDeficit.BAND
