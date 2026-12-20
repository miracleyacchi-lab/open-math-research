import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow95 : Array Nat := #[1, 533, 393, 182, 35, 597, 362, 416, 924, 863, 661, 763, 516, 179, 561, 726, 290, 211, 918, 222, 807, 929, 100, 266, 362, 545, 31, 379, 75, 597, 76, 345, 123, 788, 392, 519, 311, 446, 861, 422, 928, 370, 120, 644, 693, 405, 995, 454, 946, 458, 115, 817, 402, 358, 582, 516, 953, 861, 228, 747, 136, 839, 355, 999, 587, 1003, 838, 669, 926, 799, 454, 855, 531, 510, 876, 70, 467, 940, 127, 88, 470, 916, 409, 144, 569, 364, 304, 629, 200, 37, 956, 1007, 952, 223, 645, 939, 824, 285, 177, 170, 292, 696, 492, 986, 420, 871, 593, 765, 574, 508, 690, 163, 624, 229, 145, 607, 794, 205, 293, 854, 986, 112, 296, 553, 524, 737, 340, 299, 20, 844, 932, 328, 9, 112, 332, 445, 378, 256, 491, 143, 562, 780, 628, 271, 156, 558, 890, 404, 347, 229, 737, 172, 794, 538, 937, 594, 168, 752, 439, 306, 835, 405, 276, 267, 855, 697, 58, 41, 923]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row95 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (95 : Fin 135) (i,j) =
        (pairPilotRow95.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row95
end RectangularH3.LowDeficit.BAND
