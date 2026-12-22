import Band91LiteralFront1741

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators

def pair91seed1NumericCol0 : Fin 13 × Fin 13 → ZMod 1009 :=
  fun q => ((#[19, 561, 672, 338, 472, 345, 698, 951, 510, 936, 410, 895, 269, 157, 546, 907, 858, 485, 453, 399, 925, 162, 722, 985, 961, 119, 577, 911, 231, 626, 431, 1003, 924, 920, 708, 151, 446, 729, 843, 472, 1, 267, 154, 479, 852, 992, 925, 947, 765, 267, 378, 344, 417, 272, 166, 828, 812, 66, 836, 472, 205, 15, 647, 341, 461, 222, 532, 131, 181, 987, 628, 464, 483, 413, 963, 180, 895, 358, 222, 733, 203, 673, 283, 948, 287, 1002, 896, 831, 471, 191, 96, 223, 145, 327, 360, 784, 284, 155, 159, 110, 186, 301, 871, 80, 341, 142, 889, 394, 528, 592, 256, 688, 678, 111, 174, 122, 727, 100, 980, 172, 1002, 193, 294, 382, 411, 624, 877, 558, 499, 632, 742, 269, 263, 282, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array Nat)[q.1.val*13+q.2.val]! : ZMod 1009)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem pair91seed1_00_exact1741 :
    pair91seed1.mulVec pair91seed1NumericCol0 (0 : Fin 134) = 0 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem donor91win0_weights_exact1741 :
    raw91seed1.bandWeight 0 0 = 578 ∧ raw91seed1.bandWeight 0 1 = 516 ∧
    raw91seed1.bandWeight 0 2 = 775 := by
  decide +kernel

#print axioms pair91seed1_00_exact1741
#print axioms donor91win0_weights_exact1741
end RectangularH3.LowDeficit.BAND
