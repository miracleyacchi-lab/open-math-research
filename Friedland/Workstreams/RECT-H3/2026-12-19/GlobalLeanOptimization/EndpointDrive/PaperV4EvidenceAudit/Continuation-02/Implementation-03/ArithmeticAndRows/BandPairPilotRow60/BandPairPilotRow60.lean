import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow60 : Array Nat := #[1, 710, 438, 251, 133, 235, 313, 129, 477, 991, 234, 471, 422, 638, 948, 960, 716, 98, 598, 921, 573, 617, 624, 969, 825, 842, 884, 42, 745, 913, 528, 895, 226, 19, 915, 232, 11, 656, 727, 342, 660, 464, 77, 81, 659, 92, 731, 685, 907, 317, 651, 37, 525, 429, 907, 605, 204, 277, 867, 122, 193, 640, 761, 70, 579, 92, 744, 945, 894, 128, 431, 544, 769, 497, 362, 339, 954, 482, 192, 105, 349, 769, 311, 724, 565, 552, 774, 580, 532, 631, 304, 376, 584, 221, 539, 567, 577, 644, 72, 759, 295, 201, 521, 259, 395, 957, 471, 263, 67, 1006, 537, 505, 741, 962, 611, 389, 205, 62, 633, 922, 427, 174, 444, 235, 935, 313, 902, 382, 950, 939, 307, 26, 269, 373, 471, 506, 236, 252, 134, 528, 199, 310, 402, 594, 987, 859, 771, 300, 348, 266, 951, 818, 407, 763, 281, 436, 900, 303, 690, 893, 638, 619, 189, 65, 475, 953, 728, 120, 416]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row60 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (60 : Fin 135) (i,j) =
        (pairPilotRow60.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row60
end RectangularH3.LowDeficit.BAND
