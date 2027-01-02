import U2Packed
import U2TriangleTest
namespace RectangularH3.U2Jan.Trim
def single (a b c x y z j : Nat) :=
  Binary.branch a b c x y z (j/(a+b+c)) (j%(a+b+c))
end RectangularH3.U2Jan.Trim
