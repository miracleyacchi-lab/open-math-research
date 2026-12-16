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

private def quinaryWord (s : String) : Option Nat := do
  if s.isEmpty then none else
  s.toList.foldlM (fun v c => do
    if 'a' ≤ c && c ≤ 'y' then
      let d := c.toNat - 97
      return v * 16777216 + (d / 5) * 4096 + d % 5
    none) 0

private def treeAux (xs : Array Nat) (n start stride : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``FastBinary.Tree.leaf) (mkRawNatLit xs[start]!)
  | d+1 =>
    if n ≤ 1 then mkApp (mkConst ``FastBinary.Tree.leaf) (mkRawNatLit xs[start]!)
    else mkApp2 (mkConst ``FastBinary.Tree.fork)
      (treeAux xs ((n+1)/2) start (2*stride) d)
      (treeAux xs (n/2) (start+stride) (2*stride) d)

elab "quinary_tree% " s:str : term => do
  let some vals := (s.getString.splitOn ":").mapM quinaryWord |
    throwErrorAt s "expected words using letters a..y"
  if vals.isEmpty || vals.length > 64 then throwErrorAt s "expected 1..64 words"
  return treeAux vals.toArray vals.length 0 1 6

end RectangularH3.OrbitFixed28.Five
