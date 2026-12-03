import Mathlib

namespace ResearchVerification

/-- Exact bin budget for an odd normal dimension, with one leftover label. -/
theorem crossCarryOddBudget (d t k : ℤ)
    (_hd : 0 ≤ d) (h : (2*t+1)*(2*d+1) ≤ 2*k) :
    t*(2*d+1)+d+1 ≤ k := by
  have he : (2*t+1)*(2*d+1) = 2*(t*(2*d+1)+d)+1 := by ring
  rw [he] at h
  omega

def crossCarryCore1 : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 0, 0, 0, 788, 0, 0, 0, 385;
  0, 920, 0, 0, 0, 0, 0, 582, 0;
  0, 0, 0, 960, 0, 0, 0, 100, 0;
  617, 0, 0, 0, 0, 0, 133, 0, 0;
  0, 0, 0, 0, 89, 0, 0, 335, 0;
  0, 535, 0, 0, 0, 0, 339, 0, 0;
  0, 0, 0, 855, 0, 0, 812, 0, 0;
  0, 0, 561, 0, 0, 0, 0, 0, 562;
  0, 0, 0, 0, 0, 200, 0, 0, 308]

def crossCarryCore1Inv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 94, 583, 435, 0, 357, 319, 0, 0;
  0, 342, 189, 0, 0, 998, 903, 0, 0;
  247, 967, 387, 0, 602, 506, 840, 759, 0;
  0, 587, 882, 0, 0, 952, 368, 0, 0;
  0, 589, 843, 0, 975, 15, 328, 0, 0;
  561, 452, 736, 0, 248, 128, 41, 0, 560;
  0, 755, 550, 0, 0, 946, 834, 0, 0;
  0, 217, 523, 0, 0, 749, 705, 0, 0;
  933, 401, 269, 0, 979, 310, 52, 0, 0]

theorem crossCarryCore1RightInverse : crossCarryCore1 * crossCarryCore1Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def crossCarryCore2 : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 0, 632, 0, 0, 0, 654, 0, 0;
  206, 0, 0, 0, 0, 0, 0, 0, 860;
  0, 0, 0, 0, 825, 0, 54, 0, 0;
  0, 0, 0, 0, 0, 714, 0, 0, 577;
  0, 0, 0, 0, 0, 347, 0, 0, 0;
  0, 0, 803, 0, 0, 0, 0, 0, 868;
  0, 465, 0, 0, 0, 0, 0, 453, 0;
  0, 0, 0, 536, 0, 0, 593, 0, 0;
  539, 0, 0, 0, 0, 0, 0, 131, 0]

def crossCarryCore2Inv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 769, 0, 307, 450, 0, 0, 0, 0;
  0, 451, 0, 739, 794, 0, 447, 0, 919;
  0, 0, 0, 258, 766, 240, 0, 0, 0;
  569, 0, 0, 704, 299, 913, 0, 977, 0;
  301, 0, 839, 931, 50, 561, 0, 0, 0;
  0, 0, 0, 0, 410, 0, 0, 0, 0;
  54, 0, 0, 519, 133, 342, 0, 0, 0;
  0, 379, 0, 932, 929, 0, 0, 0, 647;
  0, 0, 0, 675, 33, 0, 0, 0, 0]

theorem crossCarryCore2RightInverse : crossCarryCore2 * crossCarryCore2Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def crossCarryCore3 : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 108, 0, 0, 750, 0, 0, 0, 0;
  0, 0, 744, 0, 0, 0, 240, 0, 0;
  552, 0, 0, 0, 0, 442, 0, 0, 0;
  0, 594, 0, 0, 0, 0, 839, 0, 0;
  0, 0, 0, 86, 0, 0, 0, 0, 447;
  0, 0, 610, 0, 0, 0, 0, 958, 0;
  680, 0, 0, 0, 0, 0, 567, 0, 0;
  0, 0, 53, 0, 0, 756, 0, 0, 0;
  0, 0, 923, 0, 0, 0, 0, 0, 867]

def crossCarryCore3Inv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 135, 900, 0, 0, 0, 87, 675, 0;
  0, 130, 194, 885, 0, 0, 899, 650, 0;
  0, 505, 327, 0, 0, 0, 886, 1002, 0;
  0, 602, 198, 0, 176, 0, 231, 653, 14;
  822, 62, 77, 34, 0, 0, 258, 310, 0;
  0, 708, 910, 0, 0, 0, 389, 513, 0;
  0, 751, 298, 0, 0, 0, 684, 728, 0;
  0, 738, 350, 0, 0, 732, 72, 767, 0;
  0, 760, 612, 0, 0, 0, 714, 459, 135]

theorem crossCarryCore3RightInverse : crossCarryCore3 * crossCarryCore3Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def crossCarryCore4 : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 412, 0, 0, 0, 0, 0, 596, 0;
  21, 0, 0, 0, 0, 0, 0, 0, 623;
  0, 0, 0, 180, 0, 0, 0, 0, 922;
  477, 0, 0, 0, 0, 0, 772, 0, 0;
  0, 562, 0, 0, 0, 0, 0, 925, 0;
  0, 0, 253, 0, 1003, 0, 0, 0, 0;
  153, 0, 0, 0, 0, 798, 0, 0, 0;
  0, 0, 0, 993, 545, 0, 0, 0, 0;
  0, 0, 0, 346, 0, 293, 0, 0, 0]

def crossCarryCore4Inv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![0, 203, 781, 0, 0, 0, 658, 0, 801;
  850, 0, 0, 0, 25, 0, 0, 0, 0;
  0, 17, 806, 0, 0, 674, 334, 922, 609;
  0, 569, 862, 0, 0, 0, 555, 0, 441;
  0, 885, 353, 0, 0, 0, 294, 872, 959;
  0, 678, 332, 0, 0, 0, 85, 0, 533;
  0, 945, 52, 579, 0, 0, 558, 0, 667;
  738, 0, 0, 0, 924, 0, 0, 0, 0;
  0, 377, 960, 0, 0, 0, 522, 0, 982]

theorem crossCarryCore4RightInverse : crossCarryCore4 * crossCarryCore4Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end ResearchVerification

#print axioms ResearchVerification.crossCarryOddBudget
#print axioms ResearchVerification.crossCarryCore1RightInverse
#print axioms ResearchVerification.crossCarryCore2RightInverse
#print axioms ResearchVerification.crossCarryCore3RightInverse
#print axioms ResearchVerification.crossCarryCore4RightInverse
