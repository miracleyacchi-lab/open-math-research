import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow130 : Array Nat := #[1, 134, 839, 609, 952, 324, 200, 351, 863, 233, 433, 616, 921, 930, 513, 313, 321, 467, 638, 344, 523, 435, 764, 99, 777, 898, 287, 116, 651, 226, 794, 160, 896, 846, 476, 277, 164, 217, 978, 342, 423, 382, 424, 686, 827, 797, 980, 518, 984, 772, 800, 174, 711, 428, 210, 138, 842, 312, 940, 338, 121, 187, 118, 70, 999, 116, 409, 460, 14, 451, 251, 1002, 356, 217, 794, 787, 826, 891, 849, 758, 966, 433, 39, 628, 288, 344, 153, 53, 341, 322, 963, 122, 204, 449, 641, 109, 177, 184, 444, 350, 174, 358, 486, 363, 586, 831, 271, 697, 904, 172, 156, 859, 209, 323, 479, 763, 900, 412, 722, 590, 676, 732, 300, 671, 325, 388, 141, 812, 533, 68, 333, 226, 903, 997, 190, 938, 6, 848, 823, 905, 911, 301, 966, 985, 820, 44, 519, 359, 296, 245, 657, 477, 462, 707, 351, 94, 655, 996, 649, 340, 1007, 330, 839, 862, 225, 256, 86, 889, 882]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row130 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (130 : Fin 135) (i,j) =
        (pairPilotRow130.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row130
end RectangularH3.LowDeficit.BAND
