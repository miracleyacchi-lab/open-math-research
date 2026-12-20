import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow97 : Array Nat := #[1, 461, 770, 398, 737, 662, 963, 927, 47, 452, 518, 387, 671, 86, 295, 635, 931, 824, 428, 80, 11, 6, 530, 152, 994, 193, 79, 95, 290, 163, 710, 839, 402, 585, 686, 393, 562, 303, 541, 187, 442, 712, 769, 595, 696, 479, 810, 717, 777, 2, 730, 361, 440, 31, 785, 563, 391, 688, 949, 244, 500, 107, 895, 768, 612, 892, 549, 720, 857, 545, 239, 337, 513, 555, 593, 943, 126, 195, 27, 339, 610, 656, 728, 721, 776, 813, 260, 96, 869, 359, 964, 944, 305, 400, 364, 527, 357, 972, 285, 981, 890, 636, 70, 781, 511, 474, 969, 569, 250, 267, 710, 476, 810, 920, 340, 1002, 830, 248, 311, 259, 831, 147, 718, 700, 853, 557, 97, 321, 121, 932, 112, 173, 475, 180, 815, 487, 902, 906, 219, 174, 503, 966, 486, 115, 547, 767, 365, 1008, 455, 764, 660, 360, 521, 39, 109, 481, 653, 351, 328, 581, 977, 434, 232, 940, 421, 528, 239, 461, 257]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row97 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (97 : Fin 135) (i,j) =
        (pairPilotRow97.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row97
end RectangularH3.LowDeficit.BAND
