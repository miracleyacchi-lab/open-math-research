import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow76 : Array Nat := #[1, 895, 536, 721, 675, 13, 98, 118, 384, 148, 541, 474, 879, 963, 199, 569, 131, 229, 411, 537, 626, 498, 255, 339, 394, 935, 512, 154, 993, 867, 522, 602, 735, 885, 862, 101, 526, 528, 34, 220, 145, 876, 207, 177, 842, 371, 735, 733, 272, 967, 353, 661, 77, 303, 912, 22, 516, 1001, 483, 5, 307, 297, 288, 174, 80, 548, 86, 109, 589, 606, 61, 227, 88, 560, 384, 831, 439, 399, 790, 750, 669, 514, 498, 180, 736, 392, 660, 885, 583, 121, 218, 581, 360, 644, 166, 683, 490, 434, 955, 115, 223, 522, 946, 145, 656, 891, 484, 764, 858, 456, 721, 724, 663, 224, 737, 172, 485, 780, 881, 354, 367, 811, 50, 765, 221, 856, 414, 218, 426, 509, 961, 427, 506, 707, 897, 385, 341, 390, 739, 968, 266, 455, 186, 36, 941, 125, 731, 84, 468, 501, 212, 707, 283, 305, 920, 365, 112, 349, 501, 32, 934, 447, 886, 99, 630, 432, 52, 620, 575]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row76 :
    ∀ i j : Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) (76 : Fin 135) (i,j) =
        (pairPilotRow76.getD (13*i.val + j.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row76
end RectangularH3.LowDeficit.BAND
