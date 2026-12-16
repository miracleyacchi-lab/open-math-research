import PackedGF2Fast
import Lean.Elab.Term

/-!
Serialize an inverse using two base-five symbols per letter a..y.  At
elaboration time this yields literal natural numbers in base 4096.  This
syntax assigns no meaning to any proposition: the kernel recomputes all
mask tests and every right-inverse row from the literal words.
-/
open Lean Lean.Elab.Term
namespace RectangularH3.OrbitFixed28.Five

private def compact5Word (s : String) : Option Nat := do
  if s.isEmpty then none else
  s.toList.foldlM (fun v c => do
    if 'a' ≤ c && c ≤ 'y' then
      let d := c.toNat - 97
      return v * 64 + (d / 5) * 8 + d % 5
    none) 0

/-- Syntax compression only: spread the 3-bit digits to 12-bit lanes
before checking the actual inverse.  The bit spreading need not be
trusted: every decoded matrix product is still checked by the kernel. -/
def compact5Expand : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | r+1, m, x =>
    let w := 2^r
    let mask := (2^(3*w)-1) * ((2^(12*m)-1) / (2^(12*w)-1))
    compact5Expand r m ((x ||| (x <<< (9*w))) &&& mask)

private def compact5Leaf (v : Nat) : Expr :=
  let r := ((v.log2)/3).log2+1
  mkApp (mkConst ``FastBinary.Tree.leaf)
    (mkApp3 (mkConst ``compact5Expand) (mkRawNatLit r) (mkRawNatLit (2^r)) (mkRawNatLit v))

private def compact5TreeAux (xs : Array Nat) (n start stride : Nat) : Nat → Expr
  | 0 => compact5Leaf xs[start]!
  | d+1 =>
    if n ≤ 1 then compact5Leaf xs[start]!
    else mkApp2 (mkConst ``FastBinary.Tree.fork)
      (compact5TreeAux xs ((n+1)/2) start (2*stride) d)
      (compact5TreeAux xs (n/2) (start+stride) (2*stride) d)

elab "compact5_tree% " s:str : term => do
  let some vals := (s.getString.splitOn ":").mapM compact5Word |
    throwErrorAt s "expected words using letters a..y"
  if vals.isEmpty || vals.length > 64 then throwErrorAt s "expected 1..64 words"
  return compact5TreeAux vals.toArray vals.length 0 1 6

end RectangularH3.OrbitFixed28.Five
