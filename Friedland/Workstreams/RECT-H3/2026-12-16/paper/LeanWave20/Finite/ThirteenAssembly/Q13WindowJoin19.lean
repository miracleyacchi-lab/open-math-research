import PackedWindowGrid
import ShortSeed13_13_30Transpose
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

def Q13_13_30_win (q : ℕ) : Bool := if q<32 then true else
  windowCheck Q13_13_30_red 2250 13 13 30 94 q 0 10 &&
    (windowCheck Q13_13_30_red 2250 13 13 30 94 q 10 10 &&
      windowCheck Q13_13_30_red 2250 13 13 30 94 q 20 10)


theorem Q13_13_30_window_join {i : ℕ} (hi : ¬ i<32)
    (h0 : windowCheck Q13_13_30_red 2250 13 13 30 94 i 0 10=true)
    (h1 : windowCheck Q13_13_30_red 2250 13 13 30 94 i 10 10=true)
    (h2 : windowCheck Q13_13_30_red 2250 13 13 30 94 i 20 10=true) :
    Q13_13_30_win i = true :=
  (if_neg hi).trans (congrArg₂ Bool.and h0 (congrArg₂ Bool.and h1 h2))


end RectangularH3.QuotientBinary
