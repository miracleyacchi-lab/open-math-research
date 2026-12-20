import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow106 : Array Nat := #[1, 903, 435, 788, 203, 558, 157, 928, 888, 122, 141, 591, 757, 458, 893, 457, 691, 146, 287, 267, 235, 77, 381, 2, 266, 619, 389, 135, 712, 805, 265, 127, 533, 779, 354, 35, 363, 856, 854, 319, 492, 532, 131, 181, 418, 642, 395, 752, 576, 583, 855, 332, 294, 115, 756, 611, 151, 594, 753, 402, 750, 553, 85, 206, 578, 573, 811, 32, 501, 284, 890, 160, 1, 288, 285, 73, 628, 900, 499, 583, 130, 711, 397, 967, 650, 950, 161, 338, 738, 281, 377, 33, 538, 229, 779, 645, 252, 136, 354, 43, 999, 617, 332, 765, 280, 590, 720, 678, 336, 854, 573, 527, 426, 863, 129, 4, 70, 909, 510, 896, 911, 889, 704, 444, 28, 1001, 917, 26, 431, 984, 224, 472, 576, 946, 67, 885, 862, 18, 139, 85, 305, 205, 56, 3, 691, 296, 346, 609, 665, 471, 766, 646, 366, 423, 764, 253, 494, 104, 982, 807, 391, 195, 874, 346, 766, 737, 33, 353, 628]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row106 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (106 : Fin 135) (i,j) =
        (pairPilotRow106.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row106
end RectangularH3.LowDeficit.BAND
