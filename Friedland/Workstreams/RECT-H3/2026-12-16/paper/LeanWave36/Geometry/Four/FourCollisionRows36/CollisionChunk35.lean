import CollisionWord35

/-! Avoid evaluating a single variable shift beyond the kernel's
primitive range. The two smaller shifts provably read the same bit. -/
namespace RectangularH3.Binary.Cluster

def short (w c e k : Nat) := (w >>> (e*c/2)).testBit (e*c-e*c/2+k)

theorem short_eq (w c e k : Nat) : short w c e k=coeff w c e k := by
  rw [short,coeff,Nat.testBit_shiftRight]
  congr 1
  omega

def localLink (D : Extra) (a b c r e : Nat) :=
  let t := D.left.at e
  let s := D.right.at e
  decide (t<r ∧ s<r) &&
  checkRange (fun i => coeff D.source.x a t i == coeff D.source.x a s i) a &&
  checkRange (fun i => coeff D.dx a e i ==
    (coeff D.direction a t i != coeff D.direction a s i)) a &&
  checkRange (fun j => short D.dy b e j == coeff D.source.y b t j) b &&
  checkRange (fun k => short D.dz c e k == coeff D.source.z c s k) c

def localColumn (D : Extra) (a b c i j k e : Nat) : Nat :=
  if coeff D.dx a e i && short D.dy b e j && short D.dz c e k
    then D.response.at e else 0

def localRow (D : Extra) (a b c r m i j : Nat) : Bool :=
  checkRange (fun k =>
    (accum (FastBinary.block D.source a b c i j k) r ^^^
    accum (localColumn D a b c i j k) m) == 2^slot b c i j k) c

theorem link_eq (D : Extra) (a b c r : Nat) :
    localLink D a b c r=anchor D a b c r := by
  funext e
  simp only [localLink,anchor,short_eq]

theorem local_eq (D : Extra) (a b c r m : Nat) :
    localRow D a b c r m=test D a b c r m := by
  have h : localColumn D a b c=extra D a b c := by
    funext i j k e
    simp only [localColumn,extra,short_eq]
  funext i j
  simp only [localRow,test,packed,h]

#print axioms link_eq
#print axioms local_eq
end RectangularH3.Binary.Cluster
