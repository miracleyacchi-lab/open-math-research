import Init.Omega
/-! Kernel-only certificate checker. Row entries are base-eight digits;
matrix entries are interpreted modulo five, including noncanonical digits. -/
namespace RectangularH3.Packed5

inductive Tree where
  | leaf : Nat → Tree
  | fork : Tree → Tree → Tree
  | window : Tree → Nat → Tree

def Tree.at (A : Tree) (i : Nat) : Nat :=
  match A with
  | .leaf n => n
  | .fork l r => if i % 2 = 0 then l.at (i/2) else r.at (i/2)
  | .window X s => X.at (s+i)

def entry (A : Tree) (i j : Nat) : Nat :=
  (A.at i >>> (3*j)) % 8

def dots (A B : Tree) (i j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => dots A B i j k + entry A i k * entry B k j

def verifyRange (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => verifyRange P n && P n

def checkRow (A B C : Tree) (k n i : Nat) : Bool :=
  verifyRange (fun j => (dots A B i j k) % 5 == (entry C i j) % 5) n

def checkBlock (A B C : Tree) (k n start count : Nat) : Bool :=
  verifyRange (fun i => checkRow A B C k n (start+i)) count

def zeroBlock (A B : Tree) (k n start count : Nat) : Bool :=
  verifyRange (fun q => verifyRange (fun j => dots A B (start+q) j k % 5 == 0) n) count

def oneBlock (A B : Tree) (k n start count : Nat) : Bool :=
  verifyRange (fun q => verifyRange (fun j => dots A B (start+q) j k % 5 ==
     (if start+q = j then 1 else 0)) n) count

theorem verifyRange_at {P : Nat → Bool} {n i : Nat}
    (h : verifyRange P n = true) (hi : i < n) : P i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [verifyRange,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

theorem checkedRow {A B C : Tree} {k n i j : Nat}
    (h : checkRow A B C k n i = true) (hj : j < n) :
    (dots A B i j k) % 5 = (entry C i j) % 5 :=
  eq_of_beq (verifyRange_at (P := fun j => (dots A B i j k) % 5 == (entry C i j) % 5) h hj)

theorem checkedBlock {A B C : Tree} {k n start count : Nat}
    (h : checkBlock A B C k n start count = true) {i : Nat}
    (h₀ : start ≤ i) (h₁ : i < start+count) : checkRow A B C k n i = true := by
  have hp := verifyRange_at (P := fun j => checkRow A B C k n (start+j)) h (i := i-start) (by omega)
  rwa [Nat.add_sub_of_le h₀] at hp

theorem checkedZero {A B : Tree} {k n start count i j : Nat}
    (h : zeroBlock A B k n start count = true)
    (h₀ : start ≤ i) (h₁ : i < start+count) (hj : j < n) :
    dots A B i j k % 5 = 0 := by
  have hp := verifyRange_at
    (P := fun q => verifyRange (fun j => dots A B (start+q) j k % 5 == 0) n) h
    (i := i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  exact eq_of_beq (verifyRange_at (P := fun j => dots A B i j k % 5 == 0) hp hj)

theorem checkedOne {A B : Tree} {k n start count i j : Nat}
    (h : oneBlock A B k n start count = true)
    (h₀ : start ≤ i) (h₁ : i < start+count) (hj : j < n) :
    dots A B i j k % 5 = if i = j then 1 else 0 := by
  have hp := verifyRange_at
    (P := fun q => verifyRange (fun j => dots A B (start+q) j k % 5 ==
        (if start+q = j then 1 else 0)) n) h (i := i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  exact eq_of_beq (verifyRange_at (P := fun j => dots A B i j k % 5 ==
     (if i = j then 1 else 0)) hp hj)

end RectangularH3.Packed5
