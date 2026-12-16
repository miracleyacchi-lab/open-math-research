import OrbitCompactFive28

/-! Serialization only. Accumulate at most ten base-64 letters at
machine width, then join a chunk by shifting. It produces the same
compact5Expand terms as the previous entry point. No proposition is
proved by the parser; only the kernel verifies the products. -/
namespace RectangularH3.OrbitFixed28.Five
open Lean Lean.Elab.Term

private def wordFast (s : String) : Option Nat := do
  if s.isEmpty then return ← none
  let mut total := 0
  let mut piece := 0
  let mut shift := 0
  for c in s.toList do
    if c < 'a' ∨ 'y' < c then return ← none
    let d := c.toNat - 97
    piece := piece * 64 + d / 5 * 8 + d % 5
    shift := shift + 6
    if shift == 60 then
      total := (total <<< 60) + piece
      piece := 0
      shift := 0
  return (total <<< shift) + piece

private def leafFast (v : Nat) : Expr :=
  let r := ((v.log2)/3).log2+1
  mkApp (mkConst ``FastBinary.Tree.leaf)
    (mkApp3 (mkConst ``compact5Expand) (mkRawNatLit r) (mkRawNatLit (2^r)) (mkRawNatLit v))

private def treeFast (xs : Array Nat) (n start stride : Nat) : Nat → Expr
  | 0 => leafFast xs[start]!
  | d+1 =>
    if n ≤ 1 then leafFast xs[start]!
    else mkApp2 (mkConst ``FastBinary.Tree.fork)
      (treeFast xs ((n+1)/2) start (2*stride) d)
      (treeFast xs (n/2) (start+stride) (2*stride) d)

elab "fastzip_tree% " s:str : term => do
  let some vals := (s.getString.splitOn ":").mapM wordFast |
    throwErrorAt s "expected words using letters a..y"
  if vals.isEmpty || vals.length > 64 then throwErrorAt s "expected 1..64 words"
  return treeFast vals.toArray vals.length 0 1 6

end RectangularH3.OrbitFixed28.Five
