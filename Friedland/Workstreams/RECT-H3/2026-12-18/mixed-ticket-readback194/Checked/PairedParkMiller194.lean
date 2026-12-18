import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Bits

namespace RectangularH3.SmallWide.Paired186
open Matrix

/-- Twenty binary factors suffice for every exponent in the five
pinned formats. This definition fixes the full witness once. -/
def catalogRawPowers194 : Array ℕ := #[48271,182605794,1914720637,854716505,1098894339,890442452,719080959,1617261148,944147713,1928592452,1491754107,560989,1176045659,208615010,1706997846,1363399672,1189788791,1335192557,1188894991,563429426]

def catalogRawPower194 (n : ℕ) : ℕ :=
  (List.range 20).foldl (fun x i => if n.testBit i then
    (x * catalogRawPowers194[i]!) % 2147483647 else x) 1

def catalogIntegerRaw194 (r b seed : ℕ) : Matrix (Fin r) (Fin b) ℤ :=
  fun i j => ((seed * catalogRawPower194 (b*i.val+j.val+1) % 2147483647) % 65521 : ℕ)

end RectangularH3.SmallWide.Paired186
