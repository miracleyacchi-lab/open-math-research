import Sixty
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000
variable {n m : ℕ}
abbrev Mat (n m : ℕ) := Fin n → Finset (Fin m)
def load (s : Finset (Fin n)) (V : Mat n m) (t : Fin m) := (s.filter (fun i=>t∈V i)).card

theorem total (s : Finset (Fin n)) (V : Mat n m) :
    ∑ t,load s V t = ∑ i ∈ s, (V i).card := by
  unfold load
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←card_filter]
  simp

theorem pick {s : Finset (Fin m)} {k : ℕ} (h : k≤s.card) :
    ∃ a : Finset (Fin m), a⊆s ∧ a.card=k := by
  obtain ⟨a,_,p,q⟩:=exists_subsuperset_card_eq (empty_subset s) (by simp : (∅ : Finset (Fin m)).card≤k) h
  exact ⟨a,p,q⟩

theorem step (s : Finset (Fin n)) (V : Mat n m) (i : Fin n) (hi : i∉s)
    (a : Finset (Fin m)) (t : Fin m) :
    load (insert i s) (Function.update V i a) t = load s V t + if t∈a then 1 else 0 := by
  unfold load
  rw [card_filter,card_filter,sum_insert hi,add_comm]
  simp only [Function.update_self]
  congr 1
  apply sum_congr rfl
  intro j h
  rw [Function.update_of_ne (show j≠i by rintro rfl;contradiction)]

theorem balance (s : Finset (Fin n)) (f : Fin n → ℕ) (h : ∀ i ∈ s, f i≤m) :
    ∃ V : Mat n m, (∀ i ∈ s,(V i).card=f i) ∧
      ∃ z : ℕ, ∀ t,z≤load s V t ∧ load s V t≤z+1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>∅,by simp,0,by simp [load]⟩
  | @insert i s hi ih =>
    obtain ⟨V,eq,z,hz⟩:=ih (fun j w=>h j (mem_insert_of_mem w))
    let low:=univ.filter (fun t=>load s V t=z)
    have choose : ∃ a : Finset (Fin m), a.card=f i ∧ (a⊆low ∨ low⊆a) := by
      rcases le_total (f i) low.card with b|b
      · obtain ⟨a,u,e⟩:=pick b
        exact ⟨a,e,.inl u⟩
      obtain ⟨a,u,_,e⟩:=exists_subsuperset_card_eq (subset_univ low) b
        (by rw [card_fin];exact h i (mem_insert_self ..))
      exact ⟨a,e,.inr u⟩
    obtain ⟨a,ea,sa⟩:=choose
    refine ⟨Function.update V i a,?_,?_⟩
    · intro j hj
      by_cases d : j=i
      · subst j;simpa using ea
      rw [Function.update_of_ne d]
      exact eq j ((mem_insert.mp hj).resolve_left d)
    rcases sa with u|u
    · refine ⟨z,fun t=>?_⟩
      rw [step s V i hi]
      have :=hz t
      split
      next ht=>have := (mem_filter.mp (u ht)).2;omega
      omega
    refine ⟨z+1,fun t=>?_⟩
    rw [step s V i hi]
    have :=hz t
    have imp : load s V t=z → t∈a:=fun w=>u (mem_filter.mpr ⟨mem_univ _,w⟩)
    split
    · omega
    next w=>have hne : load s V t ≠ z:=mt imp w;omega
#print axioms balance
end RectangularH3.Upper.Move
