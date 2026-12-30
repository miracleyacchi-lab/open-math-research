import TriAAReverse
import TriAAS001
open RectangularH3 RectangularH3.Reduction980
namespace RectangularH3.SmallW.Raw
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

theorem verifiedStarAA : StarAA:=selfOnlyAA Cert.S001.answer

theorem fiveStarAA {b c d:ℕ} (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hb:501≤b) (lo:b≤5*d) (hi:5*d≤4*b+8):
    GridSpan 5 b c (expected 5 b c):=fiveBandAA verifiedStarAA st eq hb lo hi
#print axioms verifiedStarAA
#print axioms fiveStarAA
end RectangularH3.SmallW.Raw
