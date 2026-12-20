import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow128 : Array Nat := #[1, 635, 567, 56, 687, 298, 900, 745, 503, 451, 931, 168, 142, 149, 778, 736, 272, 454, 6, 912, 15, 281, 605, 486, 816, 978, 732, 680, 345, 632, 402, 192, 932, 480, 920, 189, 417, 887, 17, 932, 546, 737, 733, 578, 261, 321, 148, 620, 588, 961, 181, 165, 5, 148, 817, 280, 408, 481, 464, 698, 497, 237, 619, 840, 710, 935, 433, 420, 901, 621, 146, 1003, 365, 111, 932, 727, 685, 591, 547, 249, 386, 362, 441, 557, 917, 888, 693, 501, 721, 77, 990, 606, 381, 542, 639, 614, 986, 540, 447, 100, 876, 155, 908, 287, 630, 486, 24, 974, 958, 66, 951, 165, 64, 601, 301, 904, 668, 127, 934, 370, 49, 475, 513, 283, 778, 314, 773, 184, 147, 881, 440, 916, 257, 424, 589, 959, 472, 884, 349, 676, 995, 263, 931, 82, 611, 80, 556, 839, 220, 143, 550, 886, 658, 667, 659, 545, 22, 853, 366, 223, 988, 502, 629, 246, 976, 841, 302, 669, 97]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row128 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (128 : Fin 135) (i,j) =
        (pairPilotRow128.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row128
end RectangularH3.LowDeficit.BAND
