import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow68 : Array Nat := #[1, 193, 950, 698, 760, 471, 410, 69, 553, 594, 143, 265, 745, 896, 389, 613, 837, 894, 254, 84, 275, 69, 481, 994, 325, 571, 601, 967, 865, 763, 692, 551, 214, 100, 392, 817, 178, 852, 758, 741, 744, 677, 610, 138, 906, 101, 679, 119, 230, 18, 619, 122, 391, 797, 138, 488, 514, 523, 888, 745, 297, 184, 418, 697, 703, 79, 112, 384, 656, 509, 885, 102, 406, 300, 512, 198, 755, 333, 110, 41, 573, 96, 862, 351, 704, 527, 290, 764, 595, 898, 221, 937, 230, 212, 194, 775, 394, 750, 77, 544, 619, 803, 91, 846, 637, 852, 759, 666, 809, 354, 848, 566, 120, 3, 281, 302, 335, 331, 316, 651, 986, 319, 515, 504, 641, 414, 868, 919, 941, 399, 483, 391, 764, 128, 813, 468, 266, 30, 723, 346, 457, 861, 631, 156, 847, 886, 925, 507, 828, 393, 674, 503, 845, 110, 980, 185, 753, 33, 978, 914, 177, 504, 985, 498, 701, 295, 725, 772, 990]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row68 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (68 : Fin 135) (i,j) =
        (pairPilotRow68.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row68
end RectangularH3.LowDeficit.BAND
