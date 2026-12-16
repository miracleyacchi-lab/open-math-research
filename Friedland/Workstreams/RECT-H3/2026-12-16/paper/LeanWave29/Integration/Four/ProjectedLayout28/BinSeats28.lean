import BinShape28
import BinProject28
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace RectangularH3.Four.Bins.Shape
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ}

abbrev Blocks (k l m J : ℕ) := Σ j : Fin J, Fin (width k l m j.val)
abbrev Seat (b k l m J : ℕ) := Fin (initial b l m J) ⊕ Blocks k l m J

theorem first_mono (b l m J : ℕ) : Monotone (first b l m J) := by
  intro i j h
  have := start_mono m l h
  unfold first
  omega

variable (H : Shape b k l m D J)
include H

theorem seat_card : Fintype.card (Seat b k l m J)=b := by
  simp only [Seat,Blocks,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range,H.prefix_sum J le_rfl]
  exact H.initial_room.1

theorem mark_bound (j : Fin J) : first b l m J j.val+width k l m j.val<m := by
  have hs := H.first_step j.val j.isLt.le
  have he := first_mono b l m J (show j.val+1 ≤ J from j.isLt)
  rw [H.first_end] at he
  have := H.hM
  have := H.hd
  omega

theorem init_bound : initial b l m J≤m := by
  have := H.initial_room.1
  have := H.hM
  omega

def index : Seat b k l m J → Fin m
  | .inl x => ⟨x.val,x.isLt.trans_le H.init_bound⟩
  | .inr ⟨j,x⟩ => ⟨first b l m J j.val+x.val, by
      have := H.mark_bound j
      omega⟩

def marker (j : Fin J) : Fin m := ⟨_,H.mark_bound j⟩

theorem index_seed (x : Fin (initial b l m J)) : (H.index (.inl x)).val=x.val := rfl
theorem index_block (j : Fin J) (x : Fin (width k l m j.val)) :
    (H.index (.inr ⟨j,x⟩)).val=first b l m J j.val+x.val := rfl

theorem mark_value (j : Fin J) :
    (H.marker j).val=first b l m J j.val+width k l m j.val := rfl

omit H in
theorem lead (b l m J : ℕ) (j : Fin J) : initial b l m J≤ first b l m J j.val := by unfold first;omega

theorem after {i j : Fin J} (h : i<j) :
    (H.marker i).val+1≤ first b l m J j.val := by
  rw [mark_value,←H.first_step i.val i.isLt.le]
  exact first_mono b l m J (show i.val+1≤j.val from h)

theorem before (j : Fin J) (x : Fin (width k l m j.val)) :
    (H.index (.inr ⟨j,x⟩)).val<(H.marker j).val := by rw [index_block,mark_value];omega

theorem avoids (p : Seat b k l m J) (j : Fin J) : H.index p ≠ H.marker j := by
  rcases p with x|⟨i,x⟩
  · exact ne_of_lt (show (H.index (.inl x)).val < (H.marker j).val by
      rw [index_seed,mark_value];have := lead b l m J j;omega)
  · rcases lt_trichotomy i j with h|rfl|h
    · have he := H.after h
      have hb := H.before i x
      exact ne_of_lt (show (H.index (.inr ⟨i,x⟩)).val < (H.marker j).val by rw [mark_value];omega)
    · exact ne_of_lt (H.before i x)
    · have he := H.after h
      exact ne_of_gt (show (H.marker j).val < (H.index (.inr ⟨i,x⟩)).val by rw [index_block];omega)

theorem index_inj : Function.Injective H.index := by
  intro p q h
  have he := congrArg Fin.val h
  rcases p with x|⟨i,x⟩ <;> rcases q with y|⟨j,y⟩
  · rw [index_seed,index_seed] at he
    exact congrArg Sum.inl (Fin.ext he)
  · rw [index_seed,index_block] at he
    have := lead b l m J j
    omega
  · rw [index_block,index_seed] at he
    have := lead b l m J i
    omega
  · rcases lt_trichotomy i j with h'|rfl|h'
    · have := H.after h'
      have := H.before i x
      rw [H.index_block j] at he
      omega
    · rw [index_block,index_block] at he
      have hxy : x=y := Fin.ext (Nat.add_left_cancel he)
      subst y;rfl
    · have := H.after h'
      have := H.before j y
      rw [H.index_block i] at he
      omega

#print axioms seat_card
#print axioms avoids
#print axioms index_inj
end
end RectangularH3.Four.Bins.Shape
