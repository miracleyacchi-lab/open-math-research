import Switch650
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 122000
variable {n m H v z G : ℕ}

/-- With one exchange it suffices to reserve room for the columns used by
    a single row, plus the rows meeting the target column. -/
theorem fill (s : Finset (Fin n)) (V : Mat n m) (f : Fin n → ℕ) (C : Fin m → ℕ)
    (lim : ∀ t,C t≤H) (ss : ∀ t,load s V t≤z+1)
    (width : ∀ i∈s,(V i).card+f i≤v+1) (row : ∀ i∈s,f i≤G)
    (budget : (∑ i∈s,f i)≤∑ t,C t) (room : reserve C v H z G) :
    ∃ O : Mat n m, (∀ i∈s,(O i).card=f i ∧ Disjoint (O i) (V i)) ∧
      ∀ t,load s O t≤C t := by
  classical
  let candidates:=univ.filter (fun O:Mat n m=>
    (∀ i∈s,(O i).card≤f i ∧ Disjoint (O i) (V i)) ∧ (∀ t,load s O t≤C t))
  have ex : candidates.Nonempty:=by
    refine ⟨fun _=>∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp [load]
  obtain ⟨O,hO,best⟩:=exists_max_image candidates (fun B=>∑ i∈s,(B i).card) ex
  obtain ⟨ok,cap⟩:=(mem_filter.mp hO).2
  refine ⟨O,?_,cap⟩
  intro i hi
  refine ⟨?_,(ok i hi).2⟩
  by_contra ne
  have short : (O i).card<f i:=lt_of_le_of_ne (ok i hi).1 ne
  have less : ∑ t,load s O t < ∑ t,C t:=by
    rw [total]
    exact lt_of_lt_of_le (sum_lt_sum (fun j hj=>(ok j hj).1) ⟨i,hi,short⟩) budget
  have openCol : ∃ t,load s O t<C t:=by
    by_contra! full
    exact (not_le.mpr less) (sum_le_sum (fun t _=>full t))
  obtain ⟨t,free⟩:=openCol
  obtain ⟨B,eq,bc,u,vu,bu,space⟩:=makeSpace cap lim
    (fun j hj=>((ok j hj).1.trans (row j hj))) ss (fun j hj=>(ok j hj).2)
    (i:=i) (by have :=width i hi;omega) room free
  let A:=Function.update B i (insert u (B i))
  have fresh : (A i).card=(O i).card+1:=by
    unfold A;rw [Function.update_self,card_insert_of_notMem bu,(eq i hi).1]
  have good : A∈candidates:=by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro j hj
      by_cases h:j=i
      · subst j
        refine ⟨by omega,?_⟩
        unfold A;rw [Function.update_self]
        exact disjoint_left.mpr fun x hx v=>by
          rcases mem_insert.mp hx with e|d
          · exact vu (e ▸ v)
          exact disjoint_left.mp (eq i hi).2 d v
      unfold A;rw [Function.update_of_ne h,(eq j hj).1]
      exact ⟨(ok j hj).1,(eq j hj).2⟩
    intro w
    have y:=changeLoad hi B (insert u (B i)) w
    change load s A w + _ = _ at y
    by_cases h:w=u
    · subst w;rw [if_neg bu,if_pos (mem_insert_self ..)] at y;omega
    have iff : w∈insert u (B i) ↔ w∈B i:=by simp [h]
    rw [if_congr iff rfl rfl] at y
    have :=bc w;omega
  apply (not_lt.mpr (best A good))
  refine sum_lt_sum ?_ ⟨i,hi,by omega⟩
  intro j hj
  by_cases h:j=i
  · subst j;omega
  unfold A;rw [Function.update_of_ne h,(eq j hj).1]
#print axioms fill
end RectangularH3.Upper.Move
