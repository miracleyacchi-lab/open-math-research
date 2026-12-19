import Mathlib.Data.Fin.Basic

namespace RectangularH3.External.G29

def pmStep (s : Nat) : Nat := (48271*s) % 2147483647

/-- State before producing coordinate j is pmAt j; the stored value
comes from the state after the next step, not its predecessor. -/
def pmAt : Nat → Nat
  | 0 => 1
  | n+1 => pmStep (pmAt n)

def pushPM (p : Nat × Array Nat) : Nat × Array Nat :=
  let s := pmStep p.1
  (s,p.2.push (s%1009))

/-- An explicitly tail-recursive implementation, suitable for generating
one tape and reading it repeatedly. -/
def pmLoop : Nat → (Nat × Array Nat) → Nat × Array Nat
  | 0,p => p
  | n+1,p => pmLoop n (pushPM p)

theorem pmLoop_commute (n : Nat) (p : Nat × Array Nat) :
    pmLoop n (pushPM p) = pushPM (pmLoop n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simpa only [pmLoop] using ih (pushPM p)

def pmTape (n : Nat) : Nat × Array Nat := pmLoop n (1,#[])

theorem pmTape_succ (n : Nat) : pmTape (n+1) = pushPM (pmTape n) :=
  pmLoop_commute n (1,#[])

theorem pmTape_state (n : Nat) : (pmTape n).1 = pmAt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pmTape_succ,pmAt]
    change pmStep (pmTape n).1 = pmStep (pmAt n)
    rw [ih]

theorem pmTape_size (n : Nat) : (pmTape n).2.size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pmTape_succ]; simp [pushPM,ih]

/-- Each bounded tape lookup is the exact Park–Miller coordinate.
No opaque array end-of-file behaviour enters the definition. -/
theorem pmTape_get {n j : Nat} (h : j < n) :
    (pmTape n).2[j]'(by simpa only [pmTape_size] using h) = pmAt (j+1)%1009 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hj : j < n
    · have ht : j < (pmTape n).2.size := by simpa only [pmTape_size] using hj
      simp only [pmTape_succ]
      change ((pmTape n).2.push (pmStep (pmTape n).1 % 1009))[j]'(by simp only [Array.size_push,pmTape_size]; omega) = _
      rw [Array.getElem_push_lt ht]
      exact ih hj
    · have hEq : j=n := by omega
      subst j
      simp only [pmTape_succ]
      change ((pmTape n).2.push (pmStep (pmTape n).1 % 1009))[n]'(by simp [Array.size_push,pmTape_size]) = _
      -- Expose the equality only in the index, not in the parameter n.
      have hLast : ((pmTape n).2.push (pmStep (pmTape n).1 % 1009))[n]'(by simp [Array.size_push,pmTape_size]) =
          pmStep (pmTape n).1 % 1009 := by
        rw [Array.getElem_push]
        simp [pmTape_size]
      rw [hLast,pmTape_state,pmAt]

def rawTape01 : Array Nat := (pmTape (608*72)).2

/-- Integer raw bounds and stride common to X and Y. -/
def raw01Entry (i : Fin 608) (j : Fin 72) : Nat :=
  rawTape01[i.val * 72 + j.val]'(by
    unfold rawTape01
    rw [pmTape_size]
    have hi := i.isLt
    have hj := j.isLt
    omega)

theorem raw01Entry_eq (i : Fin 608) (j : Fin 72) :
    raw01Entry i j = pmAt (i.val * 72 + j.val + 1)%1009 := by
  exact pmTape_get (by have hi := i.isLt; have hj := j.isLt; omega)

def rawX01Int (i : Fin 608) (j : Fin 25) : Int :=
  raw01Entry i ⟨j.val,by have := j.isLt; omega⟩
def rawY01Int (i : Fin 608) (j : Fin 47) : Int :=
  raw01Entry i ⟨25+j.val,by have := j.isLt; omega⟩

theorem rawX01Int_eq (i : Fin 608) (j : Fin 25) :
    rawX01Int i j = (pmAt (i.val*72+j.val+1)%1009 : Nat) := by
  unfold rawX01Int
  rw [raw01Entry_eq]

theorem rawY01Int_eq (i : Fin 608) (j : Fin 47) :
    rawY01Int i j = (pmAt (i.val*72+(25+j.val)+1)%1009 : Nat) := by
  unfold rawY01Int
  rw [raw01Entry_eq]

#print axioms rawX01Int_eq
#print axioms rawY01Int_eq
end RectangularH3.External.G29
