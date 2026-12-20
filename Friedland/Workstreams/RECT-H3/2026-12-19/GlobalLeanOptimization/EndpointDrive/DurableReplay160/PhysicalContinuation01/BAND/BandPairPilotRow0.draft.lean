import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow0 : Array Nat := #[1, 163, 942, 740, 511, 84, 1000, 270, 701, 393, 201, 746, 932, 848, 1000, 697, 931, 467, 602, 440, 926, 147, 294, 936, 974, 289, 1, 163, 942, 740, 511, 84, 1000, 270, 701, 393, 201, 746, 932, 2, 326, 875, 471, 13, 168, 991, 540, 393, 786, 402, 483, 855, 868, 224, 366, 596, 597, 264, 260, 272, 41, 82, 920, 759, 767, 898, 69, 374, 598, 792, 766, 999, 300, 891, 773, 896, 941, 475, 185, 894, 722, 685, 698, 405, 353, 509, 533, 57, 861, 786, 890, 828, 767, 19, 257, 337, 940, 620, 571, 253, 506, 952, 180, 820, 677, 370, 46, 516, 869, 364, 970, 161, 347, 694, 871, 542, 339, 741, 712, 803, 453, 276, 695, 394, 288, 815, 621, 618, 863, 456, 889, 620, 977, 1001, 229, 10, 71, 897, 636, 263, 96, 281, 159, 88, 218, 158, 544, 572, 329, 217, 553, 139, 278, 535, 63, 287, 970, 706, 595, 401, 251, 760, 351, 569, 913, 817, 233, 167, 985]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row0 :
    ∀ p : Fin 13 × Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (0 : Fin 135) p =
        (pairPilotRow0.getD (13*p.1.val + p.2.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row0
end RectangularH3.LowDeficit.BAND
