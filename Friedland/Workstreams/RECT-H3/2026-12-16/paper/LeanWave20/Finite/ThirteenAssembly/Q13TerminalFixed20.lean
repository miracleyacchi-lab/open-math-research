import WindowedTerminalGeneric20
import Q13WindowCombine19
import Q13Rows19

namespace RectangularH3.QuotientBinary
theorem seed_13_13_30_window : GridSpan 13 13 30 94 :=
  grid_of_mixed_30 (D:=Q13_13_30_red) (X:=Q13_13_30_xt1) (Y:=Q13_13_30_yt1)
    (a:=13) (b:=13) (r:=94) (e:=75) (W:=2250) (cut:=32)
    (by decide) Q13_13_30_old Q13_13_30_xlab Q13_13_30_ylab Q13_13_30_rows75
    Q13_13_30_ub Q13_13_30_low Q13_13_30_window75

#print axioms seed_13_13_30_window
end RectangularH3.QuotientBinary
