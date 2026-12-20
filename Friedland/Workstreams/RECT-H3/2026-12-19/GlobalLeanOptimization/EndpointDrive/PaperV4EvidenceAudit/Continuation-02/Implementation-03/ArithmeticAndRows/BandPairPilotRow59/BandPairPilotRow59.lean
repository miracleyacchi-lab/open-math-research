import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow59 : Array Nat := #[1, 626, 162, 943, 579, 702, 904, 395, 987, 179, 703, 377, 457, 874, 246, 328, 838, 537, 76, 49, 152, 952, 51, 950, 564, 863, 678, 648, 864, 657, 61, 717, 449, 425, 219, 282, 386, 329, 83, 261, 937, 913, 936, 778, 593, 847, 177, 312, 305, 854, 524, 215, 890, 172, 902, 791, 720, 209, 387, 418, 600, 897, 90, 542, 103, 629, 244, 998, 864, 951, 625, 549, 241, 288, 592, 245, 18, 897, 542, 268, 21, 552, 19, 91, 603, 182, 184, 154, 633, 516, 489, 206, 813, 75, 530, 212, 325, 568, 650, 513, 550, 531, 978, 305, 372, 802, 733, 673, 471, 822, 291, 635, 897, 1003, 185, 1002, 492, 810, 542, 50, 17, 814, 553, 715, 97, 342, 703, 354, 652, 876, 672, 928, 901, 44, 623, 541, 70, 73, 351, 217, 204, 85, 368, 172, 718, 621, 756, 706, 673, 102, 337, 252, 518, 845, 268, 911, 38, 581, 102, 519, 813, 442, 46, 884, 173, 748, 480, 200, 213]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row59 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (59 : Fin 135) (i,j) =
        (pairPilotRow59.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row59
end RectangularH3.LowDeficit.BAND
