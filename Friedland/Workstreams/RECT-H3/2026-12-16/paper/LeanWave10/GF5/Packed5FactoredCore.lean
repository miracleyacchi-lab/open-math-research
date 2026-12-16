import Packed5WideCore
namespace RectangularH3.Packed5

def relBlock (A : Tree) (f : Nat → Nat → Nat) (n start count : Nat) : Bool :=
  verifyRange (fun q => verifyRange (fun j => entry A (start+q) j % 5 == f (start+q) j % 5) n) count

theorem checkedRel {A : Tree} {f : Nat → Nat → Nat} {n start count i j : Nat}
    (h : relBlock A f n start count = true) (h₀ : start ≤ i) (h₁ : i < start+count)
    (hj : j < n) : entry A i j % 5 = f i j % 5 := by
  have hp := verifyRange_at (P := fun q => verifyRange (fun j => entry A (start+q) j % 5 ==
    f (start+q) j % 5) n) h (i := i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  exact eq_of_beq (verifyRange_at (P := fun j => entry A i j % 5 == f i j % 5) hp hj)

def flatNat (A B : Tree) (n : Nat) (i j : Nat) : Nat :=
  if j<n then entry A i j else entry B i (j-n)

def radNat (X Y : Tree) (b : Nat) (i t : Nat) : Nat :=
  entry X t (i/b) * entry Y t (i%b)

def armNat (X Y : Tree) (a b t i j : Nat) : Nat :=
  if j<a then (if j=i/b then entry Y t (i%b) else 0) else
    (if j-a=i%b then entry X t (i/b) else 0)

def donorNat (Z H G : Tree) (a b c e : Nat) (i j : Nat) : Nat :=
  let t := j/(a+b)
  let k := i/2
  entry Z t k * dots (.window H (k*2)) (.window G ((c+t)*e)) (i%2) (j%(a+b)) e

end RectangularH3.Packed5
