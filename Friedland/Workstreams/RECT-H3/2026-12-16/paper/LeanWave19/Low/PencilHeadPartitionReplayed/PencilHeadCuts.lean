import Lean.Elab.Tactic.Omega

namespace RectangularH3.ShortPencil

abbrev Head (s : Nat) := Fin (2*s+1)

def left (s : Nat) (j : Fin s) (b : Bool) : Head s :=
  ⟨2*j.val+(if b then 1 else 0),by have := j.isLt; split <;> omega⟩

def right (s : Nat) (j : Fin s) (b : Bool) : Head s :=
  ⟨2*j.val+(if b then 2 else 1),by have := j.isLt; split <;> omega⟩

def last (s : Nat) : Head s := ⟨2*s,by omega⟩

def first (s : Nat) : Head s := ⟨0,by omega⟩

theorem left_cases {s : Nat} (i : Head s) :
    i=last s ∨ ∃ j : Fin s, i=left s j false ∨ i=left s j true := by
  by_cases h : i.val=2*s
  · exact Or.inl (Fin.ext h)
  · right
    have hj : i.val/2<s := by have := i.isLt; omega
    refine ⟨⟨i.val/2,hj⟩,?_⟩
    by_cases he : i.val%2=0
    · left; apply Fin.ext; simp only [left,Bool.false_eq_true,if_false]; omega
    · right; apply Fin.ext; simp only [left,if_true]; omega

theorem right_cases {s : Nat} (i : Head s) :
    i=first s ∨ ∃ j : Fin s, i=right s j false ∨ i=right s j true := by
  by_cases h : i.val=0
  · exact Or.inl (Fin.ext h)
  · right
    have hj : (i.val-1)/2<s := by have := i.isLt; omega
    refine ⟨⟨(i.val-1)/2,hj⟩,?_⟩
    by_cases he : (i.val-1)%2=0
    · left; apply Fin.ext; simp only [right,Bool.false_eq_true,if_false]; omega
    · right; apply Fin.ext; simp only [right,if_true]; omega

theorem pair_ne (s : Nat) (j : Fin s) :
    left s j false ≠ left s j true ∧ right s j false ≠ right s j true := by
  constructor <;> intro h <;> have H:=congrArg Fin.val h <;> simp [left,right] at H


#print axioms left_cases
#print axioms right_cases
#print axioms pair_ne
end RectangularH3.ShortPencil
