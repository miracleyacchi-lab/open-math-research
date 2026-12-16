import Thin10_29_35Input
import PackedLabelsThin19
import SeedThin10_29_35Data

namespace RectangularH3.QuotientBinary
namespace Thin19
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

-- The arithmetic shards import only the binary core and one copy of the
-- data; these equalities identify that copy with the wider verifier's data.
private theorem sameD :
    Q10_29_35_red = RectangularH3.QuotientBinary.Q10_29_35_red := rfl
private theorem sameX :
    Q10_29_35_xt1 = RectangularH3.QuotientBinary.Q10_29_35_xt1 := rfl
private theorem sameY :
    Q10_29_35_yt1 = RectangularH3.QuotientBinary.Q10_29_35_yt1 := rfl

private theorem sameRow (D : Reduced) (X Y : FastBinary.Tree) (a b q : Nat) :
    labelsRow D X Y a b q = RectangularH3.QuotientBinary.labelsRow D X Y a b q := rfl

private theorem sameProduct (D : Reduced) (W a b c r q : Nat) :
    labelsProductCheck D W a b c r q =
    RectangularH3.QuotientBinary.labelsProductCheck D W a b c r q := rfl
end Thin19

theorem thin10x29x35Row (q : Nat)
    (h : Thin19.labelsRow Thin19.Q10_29_35_red Thin19.Q10_29_35_xt1
        Thin19.Q10_29_35_yt1 10 29 q = true) :
    labelsRow Q10_29_35_red Q10_29_35_xt1 Q10_29_35_yt1 10 29 q = true := by
  rw [Thin19.sameD, Thin19.sameX, Thin19.sameY, Thin19.sameRow] at h
  exact h

theorem thin10x29x35Product (q : Nat)
    (h : Thin19.labelsProductCheck Thin19.Q10_29_35_red 5215 10 29 35 141 q = true) :
    labelsProductCheck Q10_29_35_red 5215 10 29 35 141 q = true := by
  rw [Thin19.sameD, Thin19.sameProduct] at h
  exact h

#print axioms thin10x29x35Row
#print axioms thin10x29x35Product
end RectangularH3.QuotientBinary
