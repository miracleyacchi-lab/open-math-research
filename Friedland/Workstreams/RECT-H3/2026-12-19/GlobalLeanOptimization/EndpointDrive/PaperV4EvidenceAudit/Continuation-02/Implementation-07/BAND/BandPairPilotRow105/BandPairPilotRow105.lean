import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow105 : Array Nat := #[1, 794, 891, 288, 419, 66, 709, 981, 380, 461, 35, 21, 361, 552, 382, 449, 563, 227, 108, 885, 688, 897, 204, 149, 493, 499, 520, 199, 189, 428, 945, 14, 395, 575, 845, 587, 38, 830, 46, 568, 978, 579, 126, 877, 155, 121, 240, 923, 517, 709, 829, 221, 906, 956, 46, 606, 230, 265, 630, 866, 211, 949, 431, 864, 150, 62, 796, 756, 703, 753, 56, 571, 282, 353, 330, 152, 293, 184, 414, 791, 589, 170, 927, 81, 916, 516, 925, 153, 364, 622, 122, 705, 784, 557, 231, 767, 116, 390, 440, 515, 107, 459, 679, 237, 325, 755, 1001, 772, 969, 261, 373, 990, 402, 493, 276, 771, 281, 345, 491, 659, 478, 268, 572, 427, 430, 939, 632, 976, 182, 438, 429, 593, 837, 454, 149, 62, 452, 96, 571, 5, 889, 937, 492, 198, 817, 852, 520, 224, 960, 131, 510, 574, 468, 876, 122, 848, 311, 738, 635, 776, 148, 346, 537, 373, 127, 93, 795, 477, 272]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row105 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (105 : Fin 135) (i,j) =
        (pairPilotRow105.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row105
end RectangularH3.LowDeficit.BAND
