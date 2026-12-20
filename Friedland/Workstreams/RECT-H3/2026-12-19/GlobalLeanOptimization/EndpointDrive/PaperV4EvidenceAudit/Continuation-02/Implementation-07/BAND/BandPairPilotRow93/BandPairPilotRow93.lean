import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow93 : Array Nat := #[1, 553, 1004, 92, 592, 957, 55, 655, 929, 270, 968, 155, 277, 505, 781, 502, 46, 296, 983, 532, 832, 969, 135, 484, 582, 643, 270, 987, 668, 624, 418, 86, 724, 275, 598, 252, 29, 481, 124, 481, 626, 622, 865, 214, 213, 221, 247, 871, 718, 459, 898, 49, 141, 280, 304, 864, 734, 740, 692, 536, 828, 737, 273, 666, 715, 788, 885, 96, 857, 338, 393, 962, 541, 527, 870, 989, 51, 332, 385, 6, 93, 105, 895, 160, 995, 934, 479, 23, 359, 144, 700, 988, 495, 105, 86, 685, 83, 863, 371, 671, 384, 861, 781, 237, 798, 361, 46, 768, 204, 882, 503, 28, 736, 543, 579, 592, 75, 126, 57, 379, 493, 935, 511, 876, 801, 10, 723, 888, 359, 596, 161, 241, 204, 686, 466, 709, 783, 519, 237, 83, 462, 739, 201, 156, 503, 229, 226, 533, 969, 508, 271, 637, 751, 667, 973, 834, 480, 73, 627, 773, 631, 265, 166, 601, 951, 448, 500, 743, 781]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row93 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (93 : Fin 135) (i,j) =
        (pairPilotRow93.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row93
end RectangularH3.LowDeficit.BAND
