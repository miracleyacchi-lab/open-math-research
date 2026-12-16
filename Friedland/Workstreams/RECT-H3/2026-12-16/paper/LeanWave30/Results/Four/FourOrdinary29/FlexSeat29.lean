import FlexOrder29

/-! Reordered slots and the two independent direct projections. -/
namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open scoped BigOperators
open Shape (initial)
variable {b k l m D J : ℕ} (S : Order k l m J)

abbrev Blocks := Σ j : Fin J, Fin (width k l m (S.σ j).val)
abbrev Seat (b : ℕ) := Fin (initial b l m J) ⊕ S.Blocks

theorem lead' (b : ℕ) (j : Fin J) : initial b l m J≤ S.first b j.val := by unfold first;omega

variable (H : Flex b k l m D J)
include H

theorem seat_card : Fintype.card (S.Seat b)=b := by
  simp only [Seat,Blocks,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
  rw [Equiv.sum_comp S.σ (fun i => width k l m i.val),Fin.sum_univ_eq_sum_range,
    H.prefix_sum J le_rfl]
  exact H.initial_room.1

def index : S.Seat b → Fin m
  | .inl x => ⟨x.val, by have := H.initial_room.1;have := H.hM;omega⟩
  | .inr ⟨j,x⟩ => ⟨S.first b j.val+x.val,by have := S.marker_bound H j;omega⟩

def marker (j : Fin J) : Fin m := ⟨_,S.marker_bound H j⟩

theorem index_seed (x : Fin (initial b l m J)) : (S.index H (.inl x)).val=x.val := rfl
theorem index_block (j : Fin J) (x : Fin (width k l m (S.σ j).val)) :
    (S.index H (.inr ⟨j,x⟩)).val=S.first b j.val+x.val := rfl
theorem mark_value (j : Fin J) :
    (S.marker H j).val=S.first b j.val+width k l m (S.σ j).val := rfl

theorem after {i j : Fin J} (h : i<j) :
    (S.marker H i).val+1≤S.first b j.val := by
  rw [mark_value,←S.first_step]
  exact S.first_mono (show i.val+1≤j.val from h)

theorem before (j : Fin J) (x : Fin (width k l m (S.σ j).val)) :
    (S.index H (.inr ⟨j,x⟩)).val<(S.marker H j).val := by rw [index_block,mark_value];omega

theorem avoids (p : S.Seat b) (j : Fin J) : S.index H p ≠ S.marker H j := by
  rcases p with x|⟨i,x⟩
  · exact ne_of_lt (show (S.index H (.inl x)).val < (S.marker H j).val by
      rw [index_seed,mark_value];have := S.lead' b j;omega)
  · rcases lt_trichotomy i j with h|rfl|h
    · have he := S.after H h
      have hb := S.before H i x
      exact ne_of_lt (show (S.index H (.inr ⟨i,x⟩)).val < (S.marker H j).val by rw [mark_value];omega)
    · exact ne_of_lt (S.before H i x)
    · have he := S.after H h
      exact ne_of_gt (show (S.marker H j).val < (S.index H (.inr ⟨i,x⟩)).val by rw [index_block];omega)

theorem index_inj : Function.Injective (S.index H) := by
  intro p q h
  have he := congrArg Fin.val h
  rcases p with x|⟨i,x⟩ <;> rcases q with y|⟨j,y⟩
  · rw [index_seed,index_seed] at he
    exact congrArg Sum.inl (Fin.ext he)
  · rw [index_seed,index_block] at he
    have := S.lead' b j
    omega
  · rw [index_block,index_seed] at he
    have := S.lead' b i
    omega
  · rcases lt_trichotomy i j with h'|rfl|h'
    · have := S.after H h'
      have := S.before H i x
      rw [S.index_block H j] at he
      omega
    · rw [index_block,index_block] at he
      have hxy : x=y := Fin.ext (Nat.add_left_cancel he)
      subst y;rfl
    · have := S.after H h'
      have := S.before H j y
      rw [S.index_block H i] at he
      omega

theorem outside (s : Fin m) (hs : s ∉ Set.range (S.index H)) :
    width k l m (J+1)≤s.val ∧ width k l m J≤s.val := by
  have ht : initial b l m J≤s.val := by
    by_contra! hh
    exact hs ⟨.inl ⟨s.val,hh⟩,Fin.ext rfl⟩
  refine ⟨H.initial_room.2.1.trans ht,?_⟩
  by_cases h : 0<J
  · let j : Fin J := ⟨0,h⟩
    refine (S.in_room H j).trans ?_
    by_contra! hh
    let r : Fin (width k l m (S.σ j).val) := ⟨s.val-initial b l m J,by omega⟩
    apply hs
    refine ⟨.inr ⟨j,r⟩,Fin.ext ?_⟩
    rw [index_block,show j.val=0 from rfl,first_zero]
    unfold r
    dsimp
    omega
  · have hJ : J=0 := by omega
    have hk := H.small hJ
    have ht' := H.initial_room.1
    have hw := width_end k l m J
    rw [hJ] at ht' ht
    simp [start] at ht'
    omega

#print axioms seat_card
#print axioms avoids
#print axioms index_inj
#print axioms outside
end
end RectangularH3.Four.Bins.Flex.Order
