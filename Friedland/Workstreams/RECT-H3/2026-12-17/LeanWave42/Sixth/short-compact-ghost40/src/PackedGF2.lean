/-!
# Bit-parallel certificate checker for literal three-arm tangent matrices

Only ordinary natural-number operations and booleans occur in concrete checks.
A row multiplexes all right-hand sides. Its target is the one-hot integer.
The bridge from this computation to actual tangent surjectivity is separate.
-/

namespace RectangularH3.Binary

structure Data where
  x : Nat
  y : Nat
  z : Nat
  u : Nat
  v : Nat
  w : Nat

def slot (b c i j k : Nat) : Nat := (i*b+j)*c+k

def coeff (code width t i : Nat) : Bool := code.testBit (t*width+i)

def word (code n width t i : Nat) : Nat :=
  (code >>> ((t*width+i)*n)) % (2^n)

def block (d : Data) (a b c i j k t : Nat) : Nat :=
  let n := a*b*c
  let x := coeff d.x a t i
  let y := coeff d.y b t j
  let z := coeff d.z c t k
  (if y && z then word d.u n a t i else 0) ^^^
  (if x && z then word d.v n b t j else 0) ^^^
  (if x && y then word d.w n c t k else 0)

def accum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => accum f t ^^^ f t

def checkRange (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | t+1 => checkRange p t && p t

def check (d : Data) (a b c r : Nat) : Bool :=
  checkRange (fun i =>
    checkRange (fun j =>
      checkRange (fun k =>
        accum (block d a b c i j k) r == 2^(slot b c i j k)) c) b) a

theorem checked {p : Nat → Bool} {n : Nat} (h : checkRange p n = true)
    (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.1 hlt
    · exact h.2

theorem checked_row {d : Data} {a b c r : Nat} (h : check d a b c r = true)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    accum (block d a b c i j k) r = 2^(slot b c i j k) := by
  unfold check at h
  exact eq_of_beq (checked (checked (checked h i i.isLt) j j.isLt) k k.isLt)

#print axioms checked_row

end RectangularH3.Binary
