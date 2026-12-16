import PackedGF2Fast
namespace RectangularH3.QuotientBinary
open Binary (accum checkRange checked coeff)
open FastBinary (Tree)
structure Data where
  x : Nat
  y : Nat
  z : Nat
  old : Tree
  sectionQ : Tree
  proj : Tree
  u : Tree
  v : Tree

def pairCoef (d : Data) (a b i j t : Nat) : Bool :=
  coeff d.x a t i && coeff d.y b t j

def oldRow (d : Data) (a b i j e r : Nat) : Nat :=
  (accum (fun t => if pairCoef d a b i j t then d.old.at t else 0) r) ^^^
  (accum (fun q => if (d.sectionQ.at (i*b+j)).testBit q then d.proj.at q else 0) e)

def projRow (d : Data) (a b c r q k : Nat) : Nat :=
  accum (fun i => accum (fun j =>
      if (d.proj.at q).testBit (i*b+j) then
        accum (fun t =>
          (if coeff d.y b t j && coeff d.z c t k then d.u.at (t*a+i) else 0) ^^^
          (if coeff d.x a t i && coeff d.z c t k then d.v.at (t*b+j) else 0)) r
      else 0) b) a

def checkOld (d : Data) (a b e r : Nat) : Bool :=
  checkRange (fun i => checkRange (fun j => oldRow d a b i j e r == 2^(i*b+j)) b) a

def checkProj (d : Data) (a b c e r : Nat) : Bool :=
  checkRange (fun q => checkRange (fun k => projRow d a b c r q k == 2^(q*c+k)) c) e

theorem checkedOld {d : Data} {a b e r : Nat} (h : checkOld d a b e r = true)
    (i : Fin a) (j : Fin b) : oldRow d a b i j e r = 2^(i.val*b+j.val) :=
  eq_of_beq (checked (checked h i i.isLt) j j.isLt)

theorem checkedProj {d : Data} {a b c e r : Nat} (h : checkProj d a b c e r = true)
    (q : Fin e) (k : Fin c) : projRow d a b c r q k = 2^(q.val*c+k.val) :=
  eq_of_beq (checked (checked h q q.isLt) k k.isLt)

end RectangularH3.QuotientBinary
