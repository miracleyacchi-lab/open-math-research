import StarAA1320
import TriAAStar
namespace RectangularH3.SmallW.Raw
set_option Elab.async false
set_option maxHeartbeats 4500000
theorem five98 {b c d:ℕ} (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hb:98≤b) (lo:15≤d ∨ b≤6*d ∨ deficit 5 b c<d*d) (hi:5*d≤4*b+8):
    GridSpan 5 b c (expected 5 b c):=
  MediumAA.five98OfStar verifiedStarAA st eq hb lo hi
#print axioms five98
end RectangularH3.SmallW.Raw
