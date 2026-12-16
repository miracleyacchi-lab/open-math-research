import PackedGF2Fast

/-! Binary packed rows for the genuine tangent plus corrected cluster
columns. m is the number of ordered, not necessarily disjoint, edges.
The direction, middle and third bits of all additional columns are
checked against the original data before the packed rows can be used. -/
namespace RectangularH3.Binary.Cluster
open FastBinary (Tree)
structure Extra where
  source : FastBinary.Data
  direction : Nat
  left : Tree
  right : Tree
  dx : Nat
  dy : Nat
  dz : Nat
  response : Tree

def anchor (D : Extra) (a b c r e : Nat) :=
  let t := D.left.at e
  let s := D.right.at e
  decide (t<r ∧ s<r) &&
  checkRange (fun i => coeff D.source.x a t i == coeff D.source.x a s i) a &&
  checkRange (fun i => coeff D.dx a e i ==
    (coeff D.direction a t i != coeff D.direction a s i)) a &&
  checkRange (fun j => coeff D.dy b e j == coeff D.source.y b t j) b &&
  checkRange (fun k => coeff D.dz c e k == coeff D.source.z c s k) c

def extra (D : Extra) (a b c i j k e : Nat) : Nat :=
  if coeff D.dx a e i && coeff D.dy b e j && coeff D.dz c e k
    then D.response.at e else 0

def packed (D : Extra) (a b c r m i j k : Nat) :=
  accum (FastBinary.block D.source a b c i j k) r ^^^
  accum (extra D a b c i j k) m

def test (D : Extra) (a b c r m i j : Nat) : Bool :=
  checkRange (fun k => packed D a b c r m i j k == 2^slot b c i j k) c

def valid (D : Extra) (a b c r m : Nat) : Bool :=
  checkRange (anchor D a b c r) m &&
    checkRange (fun i => checkRange (test D a b c r m i) b) a

theorem row_eq {D : Extra} {a b c r m : Nat} (h : valid D a b c r m=true)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    packed D a b c r m i j k = 2^slot b c i j k := by
  rw [valid,Bool.and_eq_true] at h
  have hx := checked (checked h.2 i i.isLt) j j.isLt
  unfold test at hx
  exact eq_of_beq (checked hx k k.isLt)

theorem anchor_eq {D : Extra} {a b c r m : Nat} (h : valid D a b c r m=true)
    (e : Fin m) :
    (D.left.at e < r ∧ D.right.at e < r) ∧
    (∀ i : Fin a,coeff D.source.x a (D.left.at e) i=coeff D.source.x a (D.right.at e) i) ∧
    (∀ i : Fin a,coeff D.dx a e i=(coeff D.direction a (D.left.at e) i !=
      coeff D.direction a (D.right.at e) i)) ∧
    (∀ j : Fin b,coeff D.dy b e j=coeff D.source.y b (D.left.at e) j) ∧
    (∀ k : Fin c,coeff D.dz c e k=coeff D.source.z c (D.right.at e) k) := by
  rw [valid,Bool.and_eq_true] at h
  have hx := checked h.1 e e.isLt
  simp only [anchor,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact ⟨hx.1.1.1.1,
    fun i => eq_of_beq (checked hx.1.1.1.2 i i.isLt),
    fun i => eq_of_beq (checked hx.1.1.2 i i.isLt),
    fun j => eq_of_beq (checked hx.1.2 j j.isLt),
    fun k => eq_of_beq (checked hx.2 k k.isLt)⟩

theorem cat {p : Nat → Bool} {n m : Nat}
    (a : checkRange p n=true)
    (b : checkRange (fun j => p (n+j)) m=true) : checkRange p (n+m)=true := by
  induction m with
  | zero => exact a
  | succ m ih =>
    rw [checkRange,Bool.and_eq_true] at b
    rw [Nat.add_succ,checkRange,Bool.and_eq_true]
    exact ⟨ih b.1,b.2⟩

#print axioms row_eq
#print axioms anchor_eq
#print axioms cat
end RectangularH3.Binary.Cluster
