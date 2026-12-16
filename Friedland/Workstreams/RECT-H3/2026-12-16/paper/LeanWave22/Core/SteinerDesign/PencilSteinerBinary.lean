import PencilSteinerCount
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.ShortPencil.Steiner

open Finset
noncomputable section

variable {A : Type} [AddCommGroup A] {t : ℕ}

abbrev Point (A : Type) [Zero A] := {x : A // x≠0}

def coord (E : Point A ≃ Fin t) (i : Fin t) : A := (E.symm i).val

theorem coord_injective (E : Point A ≃ Fin t) : Function.Injective (coord E) :=
  fun _ _ h => E.symm.injective (Subtype.ext h)

theorem add_zero_imp_eq (h₂ : ∀ x : A, x+x=0) {x y : A} (h : x+y=0) : x=y := by
  calc
    x = x+(x+y) := by rw [h,add_zero]
    _ = y := by rw [←add_assoc,h₂,zero_add]

def third (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0) (i j : Fin t) (h : i≠j) : Fin t :=
  E ⟨coord E i+coord E j,fun hz => h (coord_injective E (add_zero_imp_eq h₂ hz))⟩

theorem third_coord (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0)
    (i j : Fin t) (h : i≠j) : coord E (third E h₂ i j h)=coord E i+coord E j := by
  simp [third,coord]

theorem third_ne (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0) (i j : Fin t) (h : i≠j) :
    i ≠ third E h₂ i j h ∧ j ≠ third E h₂ i j h := by
  have H := third_coord E h₂ i j h
  constructor <;> intro H'
  · rw [←H'] at H
    have H₀ := add_left_cancel ((add_zero (coord E i)).trans H)
    exact (E.symm j).property H₀.symm
  · rw [←H'] at H
    have H₀ := add_right_cancel ((zero_add (coord E j)).trans H)
    exact (E.symm i).property H₀.symm

def lines (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0) : Finset (Finset (Fin t)) :=
  ((univ : Finset (Fin t)).offDiag.attach).image fun p =>
    {p.val.1,p.val.2,third E h₂ p.val.1 p.val.2 (mem_offDiag.mp p.property).2.2}

theorem member_line (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0)
    (i j : Fin t) (h : i≠j) : {i,j,third E h₂ i j h} ∈ lines E h₂ := by
  let p : (↑((univ : Finset (Fin t)).offDiag) : Type) := ⟨(i,j),by simp [mem_offDiag,h]⟩
  exact mem_image.mpr ⟨p,mem_attach _ _,rfl⟩

theorem member_properties (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0)
    (s : Finset (Fin t)) (h : s∈lines E h₂) : s.card=3 ∧ (∑ i∈s, coord E i)=0 := by
  obtain ⟨⟨⟨i,j⟩,hp⟩,_,rfl⟩ := mem_image.mp h
  have hi := (mem_offDiag.mp hp).2.2
  obtain ⟨hi',hj'⟩ := third_ne E h₂ i j hi
  have hL : i∉({j,third E h₂ i j hi} : Finset (Fin t)) := by simp [hi,hi']
  have hR : j∉({third E h₂ i j hi} : Finset (Fin t)) := by simpa using hj'
  constructor
  · rw [card_insert_of_notMem hL,card_insert_of_notMem hR,card_singleton]
  · rw [sum_insert hL,sum_insert hR,sum_singleton,third_coord,←add_assoc,h₂]

theorem line_unique (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0)
    (i j : Fin t) (h : i≠j) :
    ∃! s : ↑(lines E h₂), i∈s.val ∧ j∈s.val := by
  let l : ↑(lines E h₂) := ⟨_,member_line E h₂ i j h⟩
  refine ⟨l,by simp [l],?_⟩
  rintro s ⟨hi,hj⟩
  obtain ⟨hC,hS⟩ := member_properties E h₂ s.val s.property
  obtain ⟨k,hk,hik,hjk⟩ := triangle s.val hC h hi hj
  rw [hk,sum_insert (show i∉({j,k}:Finset (Fin t)) by simp [h,hik]),
    sum_insert (show j∉({k}:Finset (Fin t)) by simpa using hjk),sum_singleton,←add_assoc] at hS
  have hk' : k=third E h₂ i j h := coord_injective E <|
    (add_zero_imp_eq h₂ hS).symm.trans (third_coord E h₂ i j h).symm
  apply Subtype.ext
  simpa only [hk'] using hk

/-- The nonzero points of any binary group give a Steiner triangle
decomposition with its exact line count. -/
def binary_design (E : Point A ≃ Fin t) (h₂ : ∀ x : A, x+x=0) : Design t (lines E h₂).card :=
  Design.ofSteiner _ (fun _ hs => (member_properties E h₂ _ hs).1) (line_unique E h₂)

#print axioms binary_design
end
end RectangularH3.ShortPencil.Steiner
