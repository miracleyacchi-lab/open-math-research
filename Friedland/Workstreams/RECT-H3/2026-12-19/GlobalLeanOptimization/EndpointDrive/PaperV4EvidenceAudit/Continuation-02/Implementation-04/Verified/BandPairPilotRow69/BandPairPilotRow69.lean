import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow69 : Array Nat := #[1, 222, 567, 711, 213, 357, 972, 177, 764, 439, 33, 654, 929, 619, 194, 850, 185, 677, 12, 304, 591, 704, 320, 247, 217, 930, 663, 881, 573, 190, 968, 585, 694, 307, 14, 465, 690, 741, 437, 186, 932, 526, 67, 267, 817, 181, 634, 844, 934, 84, 564, 255, 564, 92, 944, 431, 61, 557, 321, 946, 53, 391, 450, 571, 285, 452, 453, 1007, 510, 421, 933, 429, 293, 250, 664, 790, 980, 164, 224, 287, 883, 851, 289, 257, 793, 297, 615, 463, 329, 191, 242, 920, 422, 996, 288, 214, 515, 266, 391, 616, 280, 90, 316, 57, 35, 707, 674, 669, 392, 387, 723, 141, 506, 230, 146, 692, 227, 920, 422, 996, 288, 214, 515, 266, 391, 616, 280, 90, 316, 57, 715, 317, 796, 838, 945, 987, 788, 430, 391, 86, 388, 443, 313, 825, 521, 608, 346, 159, 906, 754, 729, 684, 953, 991, 744, 594, 966, 544, 844, 706, 931, 793, 582, 461, 445, 294, 599, 130, 413]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row69 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (69 : Fin 135) (i,j) =
        (pairPilotRow69.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row69
end RectangularH3.LowDeficit.BAND
