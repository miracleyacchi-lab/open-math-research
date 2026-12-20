import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow74 : Array Nat := #[1, 260, 344, 556, 131, 833, 299, 900, 234, 335, 422, 603, 828, 590, 32, 151, 115, 606, 87, 844, 266, 836, 895, 766, 602, 164, 625, 51, 83, 404, 146, 990, 210, 487, 954, 512, 401, 518, 892, 503, 619, 493, 175, 308, 264, 56, 668, 658, 2, 376, 609, 776, 66, 7, 506, 372, 574, 492, 563, 878, 309, 921, 609, 447, 162, 765, 127, 820, 551, 324, 566, 701, 362, 417, 998, 959, 182, 777, 918, 556, 984, 863, 187, 881, 34, 838, 904, 794, 949, 622, 327, 211, 374, 945, 272, 398, 197, 531, 208, 942, 55, 250, 99, 151, 319, 202, 764, 789, 420, 360, 535, 544, 989, 920, 421, 647, 783, 689, 547, 910, 673, 458, 825, 175, 574, 795, 763, 166, 768, 407, 965, 668, 1008, 761, 290, 681, 970, 760, 803, 395, 603, 711, 901, 916, 36, 296, 760, 934, 224, 445, 47, 436, 124, 105, 425, 689, 800, 146, 752, 840, 873, 460, 67, 583, 535, 615, 594, 98, 496]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row74 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (74 : Fin 135) (i,j) =
        (pairPilotRow74.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row74
end RectangularH3.LowDeficit.BAND
