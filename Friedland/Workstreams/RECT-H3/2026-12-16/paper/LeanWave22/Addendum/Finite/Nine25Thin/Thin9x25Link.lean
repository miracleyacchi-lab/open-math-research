import ShortSeed9_25_27Transpose
import PackedLabelsThin19
import SeedThin9_25_27Data

namespace RectangularH3.QuotientBinary
namespace Thin19
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

-- The arithmetic shards import only the binary core and one copy of the
-- data; these equalities identify that copy with the wider verifier's data.
private theorem sameD :
    Q9_25_27_red = RectangularH3.QuotientBinary.Q9_25_27_red := rfl
private theorem sameX :
    Q9_25_27_xt1 = RectangularH3.QuotientBinary.Q9_25_27_xt1 := rfl
private theorem sameY :
    Q9_25_27_yt1 = RectangularH3.QuotientBinary.Q9_25_27_yt1 := rfl

private theorem sameRow (D : Reduced) (X Y : FastBinary.Tree) (a b q : Nat) :
    labelsRow D X Y a b q = RectangularH3.QuotientBinary.labelsRow D X Y a b q := rfl

private theorem sameProduct (D : Reduced) (W a b c r q : Nat) :
    labelsProductCheck D W a b c r q =
    RectangularH3.QuotientBinary.labelsProductCheck D W a b c r q := rfl
end Thin19

theorem thin9x25Row (q : Nat)
    (h : Thin19.labelsRow Thin19.Q9_25_27_red Thin19.Q9_25_27_xt1
        Thin19.Q9_25_27_yt1 9 25 q = true) :
    labelsRow Q9_25_27_red Q9_25_27_xt1 Q9_25_27_yt1 9 25 q = true := by
  rw [Thin19.sameD, Thin19.sameX, Thin19.sameY, Thin19.sameRow] at h
  exact h

theorem thin9x25Product (q : Nat)
    (h : Thin19.labelsProductCheck Thin19.Q9_25_27_red 3294 9 25 27 103 q = true) :
    labelsProductCheck Q9_25_27_red 3294 9 25 27 103 q = true := by
  rw [Thin19.sameD, Thin19.sameProduct] at h
  exact h

#print axioms thin9x25Row
#print axioms thin9x25Product
end RectangularH3.QuotientBinary
