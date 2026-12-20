import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow65 : Array Nat := #[1, 377, 87, 873, 602, 593, 374, 361, 597, 955, 635, 324, 968, 287, 236, 753, 319, 235, 679, 384, 689, 818, 646, 625, 160, 341, 394, 215, 981, 902, 73, 563, 42, 974, 121, 922, 967, 522, 999, 157, 667, 542, 846, 677, 273, 196, 173, 901, 603, 813, 418, 626, 764, 463, 883, 23, 833, 11, 189, 347, 40, 113, 820, 331, 964, 249, 36, 474, 442, 566, 343, 298, 88, 330, 680, 711, 965, 890, 153, 168, 194, 381, 287, 928, 718, 747, 531, 819, 291, 131, 790, 411, 570, 442, 608, 217, 554, 346, 48, 180, 4, 663, 985, 302, 782, 186, 431, 602, 570, 595, 867, 791, 696, 150, 142, 109, 226, 440, 404, 947, 700, 522, 598, 93, 427, 340, 456, 916, 291, 122, 143, 434, 333, 732, 321, 43, 5, 164, 615, 350, 1004, 927, 191, 71, 533, 123, 434, 364, 734, 320, 406, 9, 202, 689, 806, 116, 605, 51, 167, 458, 970, 570, 254, 461, 972, 627, 755, 274, 420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row65 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (65 : Fin 135) (i,j) =
        (pairPilotRow65.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row65
end RectangularH3.LowDeficit.BAND
