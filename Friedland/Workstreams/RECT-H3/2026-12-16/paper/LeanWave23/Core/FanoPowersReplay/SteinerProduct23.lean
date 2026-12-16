import PencilSteinerCount
import Mathlib.Tactic.Tauto

namespace RectangularH3.ShortPencil.Steiner
open Finset
noncomputable section

/-- Idempotent, commutative, involutive multiplication. Powers do not
need any further design existence theorem. -/
structure SteinerLaw (A : Type*) where
  op : A → A → A
  idem : ∀ x, op x x=x
  comm : ∀ x y, op x y=op y x
  inv : ∀ x y, op x (op x y)=y

variable {A : Type*} (Q : SteinerLaw A)

def SteinerLaw.power (j : ℕ) : SteinerLaw (Fin j → A) where
  op x y i := Q.op (x i) (y i)
  idem x := funext fun i => Q.idem (x i)
  comm x y := funext fun i => Q.comm (x i) (y i)
  inv x y := funext fun i => Q.inv (x i) (y i)

def SteinerLaw.reindex {B : Type*} (E : A ≃ B) : SteinerLaw B where
  op x y := E (Q.op (E.symm x) (E.symm y))
  idem x := by rw [Q.idem,E.apply_symm_apply]
  comm x y := by rw [Q.comm]
  inv x y := by rw [E.symm_apply_apply,Q.inv,E.apply_symm_apply]

theorem SteinerLaw.cycle (x y : A) : Q.op y (Q.op x y)=x := by
  rw [Q.comm x y,Q.inv]

theorem SteinerLaw.op_ne {x y : A} (h : x≠y) : x≠Q.op x y ∧ y≠Q.op x y := by
  constructor <;> intro H
  · have e := Q.inv x y
    rw [← H,Q.idem] at e
    exact h e
  · have e := Q.cycle x y
    rw [← H,Q.idem] at e
    exact h e.symm

variable [DecidableEq A]

def opTriple (x y : A) : Finset A := {x,y,Q.op x y}

theorem opTriple_card {x y : A} (h : x≠y) : (opTriple Q x y).card=3 := by
  have H := Q.op_ne h
  unfold opTriple
  rw [card_insert_of_notMem (by simp [h,H.1]),card_insert_of_notMem (by simp [H.2]),card_singleton]

theorem opTriple_invariant {x y u v : A} (huv : u≠v)
    (hu : u∈opTriple Q x y) (hv : v∈opTriple Q x y) :
    opTriple Q u v = opTriple Q x y := by
  have e₁ := Q.inv x y
  have e₂ := Q.cycle x y
  have e₃ := (Q.comm (Q.op x y) x).trans e₁
  have e₄ := (Q.comm (Q.op x y) y).trans e₂
  have e₅ := Q.comm y x
  simp only [opTriple,mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    try exact False.elim (huv rfl)
  all_goals ext p
  all_goals simp only [opTriple,mem_insert,mem_singleton,e₁,e₂,e₃,e₄,e₅]
  all_goals tauto

def opLines (t : ℕ) (Q : SteinerLaw (Fin t)) : Finset (Finset (Fin t)) :=
  (Finset.univ : Finset (Fin t)).offDiag.image (fun p => opTriple Q p.1 p.2)

theorem opLines_cover (t : ℕ) (Q : SteinerLaw (Fin t)) (x y : Fin t) (hxy : x≠y) :
    ∃! s : ↑(opLines t Q), x∈s.val ∧ y∈s.val := by
  have hx : opTriple Q x y∈opLines t Q :=
    mem_image.mpr ⟨(x,y),by simp [mem_offDiag,hxy],rfl⟩
  refine ⟨⟨opTriple Q x y,hx⟩,by simp [opTriple],?_⟩
  rintro ⟨S,hS⟩ ⟨a,b⟩
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hS
  exact Subtype.ext (opTriple_invariant Q hxy a b).symm

def designOfLaw (t : ℕ) (Q : SteinerLaw (Fin t)) : Design t (opLines t Q).card :=
  Design.ofSteiner _ (fun _ hs => by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hs
    exact opTriple_card Q (mem_offDiag.mp h).2.2) (opLines_cover t Q)

#print axioms designOfLaw
end
end RectangularH3.ShortPencil.Steiner
