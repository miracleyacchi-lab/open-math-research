import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Basic

namespace RectangularH3.Split26

abbrev XLab (R B C : Type*) := R ⊕ (B ⊕ C)
abbrev YLab (R A C : Type*) := R ⊕ (A ⊕ C)
abbrev ZLab (R A B : Type*) := R ⊕ (A ⊕ B)
abbrev Par (I J K R A B C : Type*) :=
  (XLab R B C × I) ⊕ ((YLab R A C × J) ⊕ (ZLab R A B × K))
abbrev Col (I J K R A B C : Type*) :=
  (R × (I ⊕ (J ⊕ K))) ⊕ ((A × I) ⊕ ((B × J) ⊕ (C × K)))
abbrev Row (I J K : Type*) := I × J × K

variable {I J K R A B C F : Type*}

def x (p : Par I J K R A B C → F) (t : XLab R B C) (i : I) : F := p (.inl (t,i))
def y (p : Par I J K R A B C → F) (t : YLab R A C) (j : J) : F := p (.inr (.inl (t,j)))
def z (p : Par I J K R A B C → F) (t : ZLab R A B) (k : K) : F := p (.inr (.inr (t,k)))

def matrix [Mul F] [Zero F] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (p : Par I J K R A B C → F) : Matrix (Row I J K) (Col I J K R A B C) F
  | (i,j,k), .inl (t,.inl u) => if i=u then y p (.inl t) j * z p (.inl t) k else 0
  | (i,j,k), .inl (t,.inr (.inl v)) => if j=v then x p (.inl t) i * z p (.inl t) k else 0
  | (i,j,k), .inl (t,.inr (.inr w)) => if k=w then x p (.inl t) i * y p (.inl t) j else 0
  | (i,j,k), .inr (.inl (t,u)) => if i=u then y p (.inr (.inl t)) j * z p (.inr (.inl t)) k else 0
  | (i,j,k), .inr (.inr (.inl (t,v))) => if j=v then x p (.inr (.inl t)) i * z p (.inr (.inr t)) k else 0
  | (i,j,k), .inr (.inr (.inr (t,w))) => if k=w then x p (.inr (.inr t)) i * y p (.inr (.inr t)) j else 0

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C]

def At (p : Par I J K R A B C → ℂ) : Prop := Function.Surjective (matrix p).mulVec

def Realized (I J K R A B C : Type*) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C] : Prop :=
  ∃ p : Par I J K R A B C → ℂ, At p

end RectangularH3.Split26
