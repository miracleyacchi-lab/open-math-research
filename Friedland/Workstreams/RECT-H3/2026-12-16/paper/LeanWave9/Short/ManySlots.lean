import ShortHardQuota
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The paper's residual endpoint matching on parts, with explicit
individual slots and reserved edges. -/
namespace RectangularH3.ShortEdges.Many
open scoped BigOperators

variable {ell q k u : ℕ}

abbrev Vert (ell u : ℕ) := Fin ell ⊕ (Fin ell ⊕ Fin u)
abbrev Part (ell u : ℕ) := Fin ell ⊕ Fin u

def lo (i : Fin ell) : Vert ell u := .inl i
def hi (i : Fin ell) : Vert ell u := .inr (.inl i)
def ex (i : Fin u) : Vert ell u := .inr (.inr i)

def part : Vert ell u → Part ell u
  | .inl i => .inl i
  | .inr (.inl i) => .inl i
  | .inr (.inr i) => .inr i

def cap (k : ℕ) : Part ell u → ℕ := Sum.elim (fun _ => 2*k-1) (fun _ => k+1)
def deg (k : ℕ) : Vert ell u → ℕ := Sum.elim (fun _ => k) (fun _ => k+1)

abbrev PSlot (ell u k : ℕ) := Σ i : Part ell u, Fin (cap k i)
abbrev Slot (ell u k : ℕ) := Σ i : Vert ell u, Fin (deg k i)

def half (hk : 0<k) : Fin (2*k-1) ≃ Fin (k-1) ⊕ Fin k :=
  (finCongr (by omega : 2*k-1=(k-1)+k)).trans finSumFinEquiv.symm

def assign (hk : 0<k) : PSlot ell u k → Slot ell u k
  | ⟨.inl i,j⟩ => match half hk j with
    | .inl l => ⟨lo i, ⟨l.val,by have := l.isLt; change l.val<k; omega⟩⟩
    | .inr l => ⟨hi i, ⟨l.val,by have := l.isLt; change l.val<k+1; omega⟩⟩
  | ⟨.inr i,j⟩ => ⟨ex i,j⟩

theorem assign_part (hk : 0<k) (s : PSlot ell u k) : part (assign hk s).1=s.1 := by
  rcases s with ⟨i|i,j⟩
  · cases h : half hk j <;> simp only [assign,h] <;> rfl
  · rfl

theorem assign_inj (hk : 0<k) : Function.Injective (assign (ell:=ell) (u:=u) hk) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have hp := congrArg (fun s => part s.1) he
  rw [assign_part,assign_part] at hp
  change i=i' at hp
  subst i'
  cases i with
  | inr i =>
    change (⟨ex i,j⟩ : Slot ell u k) = ⟨ex i,j'⟩ at he
    have hv := congrArg (fun s : Slot ell u k => s.2.val) he
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  | inl i =>
    change assign hk ⟨Sum.inl i,j⟩ = assign hk ⟨Sum.inl i,j'⟩ at he
    have hEq : half hk j = half hk j' := by
      cases h : half hk j with
      | inl t =>
        cases h' : half hk j' with
        | inl t' =>
          simp only [assign,h,h'] at he
          exact congrArg Sum.inl (Fin.ext (congrArg (fun s : Slot ell u k => s.2.val) he))
        | inr t' =>
          simp only [assign,h,h'] at he
          have hbad := congrArg (fun s : Slot ell u k => s.1) he
          simp [lo, hi] at hbad
      | inr t =>
        cases h' : half hk j' with
        | inl t' =>
          simp only [assign,h,h'] at he
          have hbad := congrArg (fun s : Slot ell u k => s.1) he
          simp [lo, hi] at hbad
        | inr t' =>
          simp only [assign,h,h'] at he
          exact congrArg Sum.inr (Fin.ext (congrArg (fun s : Slot ell u k => s.2.val) he))
    exact Sigma.ext rfl (heq_of_eq ((half hk).injective hEq))

theorem assign_low_eq (hk : 0<k) (i : Fin ell) (j : Fin (2*k-1)) (l : Fin (k-1))
    (ht : half hk j=.inl l) :
    assign (u:=u) hk ⟨.inl i,j⟩ = ⟨lo i, ⟨l.val,by have := l.isLt; change l.val<k; omega⟩⟩ := by
  simp only [assign, ht]

theorem assign_high_eq (hk : 0<k) (i : Fin ell) (j : Fin (2*k-1)) (l : Fin k)
    (ht : half hk j=.inr l) :
    assign (u:=u) hk ⟨.inl i,j⟩ = ⟨hi i, ⟨l.val,by have := l.isLt; change l.val<k+1; omega⟩⟩ := by
  simp only [assign, ht]

def reserved (hk : 0<k) (i : Fin ell) : Bool → Slot ell u k
  | false => ⟨hi i, ⟨k,by change k<k+1; omega⟩⟩
  | true => ⟨lo (finRotate ell i), ⟨k-1,by change k-1<k; omega⟩⟩

end RectangularH3.ShortEdges.Many
