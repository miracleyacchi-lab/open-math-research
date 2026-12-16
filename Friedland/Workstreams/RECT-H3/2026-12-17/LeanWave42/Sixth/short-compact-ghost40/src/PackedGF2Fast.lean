import PackedGF2

namespace RectangularH3.FastBinary

open Binary (slot coeff accum checkRange checked)
inductive Tree where
  | leaf : Nat → Tree
  | fork : Tree → Tree → Tree

def Tree.at (t : Tree) (i : Nat) : Nat :=
  match t with
  | .leaf n => n
  | .fork l r => if i % 2 = 0 then l.at (i/2) else r.at (i/2)

structure Data where
  x : Nat
  y : Nat
  z : Nat
  u : Tree
  v : Tree
  w : Tree

def word (code : Tree) (width t i : Nat) : Nat :=
  code.at (t*width+i)

def block (d : Data) (a b c i j k t : Nat) : Nat :=
  let x := coeff d.x a t i
  let y := coeff d.y b t j
  let z := coeff d.z c t k
  (if y && z then word d.u a t i else 0) ^^^
  (if x && z then word d.v b t j else 0) ^^^
  (if x && y then word d.w c t k else 0)

def check (d : Data) (a b c r : Nat) : Bool :=
  checkRange (fun i =>
    checkRange (fun j =>
      checkRange (fun k =>
        accum (block d a b c i j k) r == 2^(slot b c i j k)) c) b) a

theorem checked_row {d : Data} {a b c r : Nat} (h : check d a b c r = true)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    accum (block d a b c i j k) r = 2^(slot b c i j k) := by
  unfold check at h
  exact eq_of_beq (checked (checked (checked h i i.isLt) j j.isLt) k k.isLt)

#print axioms checked_row

end RectangularH3.FastBinary
