import Move626
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 87000
variable {n m z H v o : ℕ} {s : Finset (Fin n)} {V : Mat n m}

theorem tight (h : ∃ b, ∀ t,b≤load s V t ∧ load s V t≤b+1)
    (lo : m*z≤∑ t,load s V t) (hi : ∑ t,load s V t<m*(z+1)) (t : Fin m) :
    z≤load s V t ∧ load s V t≤z+1 := by
  obtain ⟨b,hb⟩:=h
  constructor
  · by_contra! bad
    have k :=sum_lt_sum (s:=univ) (f:=load s V) (g:=fun _=>z)
      (fun i _=>by have :=hb i;have :=(hb t).1;omega) ⟨t,mem_univ _,bad⟩
    simp only [sum_const,card_fin,smul_eq_mul] at k
    omega
  by_contra! bad
  have k:=sum_le_sum (s:=univ) (g:=load s V) (f:=fun _=>z+1)
    (fun i _=>by have :=(hb i).1;have :=(hb t).2;omega)
  simp only [sum_const,card_fin,smul_eq_mul] at k
  omega

theorem avoid (s : Finset (Fin n)) (V : Mat n m) (f : Fin n → ℕ) (C : Fin m → ℕ)
    (lim : ∀ t,C t≤H) (width : ∀ i∈s, (V i).card + f i ≤ v+1)
    (room : (∑ i∈s,f i) + v*H < ∑ t,C t) :
    ∃ O : Mat n m, (∀ i∈s,(O i).card=f i ∧ Disjoint (O i) (V i)) ∧
      ∀ t,load s O t≤C t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>∅,by simp,by simp [load]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at room
    obtain ⟨O,eq,cap⟩:=ih (fun j hj=>width j (mem_insert_of_mem hj)) (by omega)
    let free:=univ.filter (fun t=>load s O t<C t)
    have enough : f i≤(free \ V i).card := by
      by_contra! bad
      have card : free.card≤v := by
        have w:=width i (mem_insert_self ..)
        have ss : free ⊆ (free \ V i) ∪ V i := by
          intro t ht
          by_cases e:t∈V i
          · exact mem_union.mpr (.inr e)
          exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ht,e⟩))
        have k:=(card_le_card ss).trans (card_union_le ..)
        omega
      have bound : ∑ t,C t ≤ ∑ t, (load s O t + if t∈free then H else 0) := by
        apply sum_le_sum
        intro t _
        by_cases k : load s O t<C t
        · have r:t∈free:=mem_filter.mpr ⟨mem_univ _,k⟩
          rw [if_pos r]
          exact (lim t).trans (Nat.le_add_left ..)
        exact (le_of_not_gt k).trans (Nat.le_add_right ..)
      rw [sum_add_distrib,total,sum_congr (s₁:=s) rfl (show ∀ j∈s,(O j).card=f j from fun j h=>(eq j h).1),
        ←sum_filter,show univ.filter (fun t=>t∈free)=free by ext;simp,sum_const,smul_eq_mul] at bound
      have :=Nat.mul_le_mul_right H card
      change ∑ t,C t ≤ (∑ x ∈ s, f x) + free.card*H at bound
      omega
    obtain ⟨a,sub,sz⟩:=pick enough
    refine ⟨Function.update O i a,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|w
      · rw [Function.update_self]
        exact ⟨sz,disjoint_left.mpr (fun _ e=> (mem_sdiff.mp (sub e)).2)⟩
      rw [Function.update_of_ne (show j≠i by rintro rfl;contradiction)]
      exact eq j w
    intro t
    rw [step s O i hi]
    split
    next ht=>exact (mem_filter.mp (mem_sdiff.mp (sub ht)).1).2
    simpa using cap t
#print axioms avoid
#print axioms tight
end RectangularH3.Upper.Move
