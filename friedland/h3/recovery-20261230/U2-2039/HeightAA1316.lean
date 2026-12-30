import HigherAAFull
import WidthAA1312
namespace RectangularH3.SmallW.Raw
set_option Elab.async false
set_option maxHeartbeats 4500000

theorem sixLarge1316 {b c d:ℕ} (st:Strict 6 b c) (hb:25000≤b)
    (eq:deficit 6 b c=L 6 b+d) (lo:15≤d)
    (hi:10000*deficit 6 b c≤21688*L 6 b):
    GridSpan 6 b c (expected 6 b c):=by
  by_cases w:20*d≤21*L 6 b
  · exact sixComplete55 st eq (by omega) lo w
  have line:L 6 b=b+4:=by unfold L;omega
  exact HigherSix.band st hb eq (by omega) hi

#print axioms sixLarge1316
end RectangularH3.SmallW.Raw
