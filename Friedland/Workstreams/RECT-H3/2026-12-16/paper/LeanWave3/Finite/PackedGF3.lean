import PackedGF2
namespace RectangularH3.Ternary
open Binary (slot coeff word checkRange checked)
abbrev W := Nat × Nat
def norm (v : W) : W := (v.1 ^^^ (v.1 &&& v.2), v.2 ^^^ (v.1 &&& v.2))
def add (v w : W) : W :=
  let v := norm v
  let w := norm w
  let a := v.1 ||| v.2
  let b := w.1 ||| w.2
  ((v.1 ^^^ (v.1 &&& b)) ||| (w.1 ^^^ (w.1 &&& a)) ||| (v.2 &&& w.2),
   (v.2 ^^^ (v.2 &&& b)) ||| (w.2 ^^^ (w.2 &&& a)) ||| (v.1 &&& w.1))
def select (w : W) (p q : Bool) : W :=
  match p,q with
  | true,false => w
  | false,true => (w.2,w.1)
  | _,_ => (0,0)
def mul (w : W) (x y : Bool × Bool) : W := select (select w x.1 x.2) y.1 y.2
structure Data where
  x : W
  y : W
  z : W
  u : W
  v : W
  w : W
def fac (p : W) (a t i : Nat) : Bool × Bool := (coeff p.1 a t i, coeff p.2 a t i)
def resp (p : W) (n a t i : Nat) : W := (word p.1 n a t i, word p.2 n a t i)
def block (d : Data) (a b c i j k t : Nat) : W :=
  let n := a*b*c
  let x := fac d.x a t i
  let y := fac d.y b t j
  let z := fac d.z c t k
  add (add (mul (resp d.u n a t i) y z) (mul (resp d.v n b t j) x z))
    (mul (resp d.w n c t k) x y)
def accum (f : Nat → W) : Nat → W
  | 0 => (0,0)
  | r+1 => add (accum f r) (f r)
def check (d : Data) (a b c r : Nat) : Bool :=
  checkRange (fun i => checkRange (fun j => checkRange (fun k =>
      accum (block d a b c i j k) r == (2^(slot b c i j k), 0)) c) b) a
theorem checked_row {d : Data} {a b c r : Nat} (h : check d a b c r = true)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    accum (block d a b c i j k) r = (2^(slot b c i j k), 0) := by
  unfold check at h
  exact eq_of_beq (checked (checked (checked h i i.isLt) j j.isLt) k k.isLt)
end RectangularH3.Ternary
