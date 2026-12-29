import Choice790
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 135000
variable {n m H:ℕ} {s:Finset (Fin n)} {V O:Mat n m}

/-- Balance the all-direction and omitted slots simultaneously. A transfer
    uses at most two columns and leaves all first loads fixed. -/
theorem equal791 (s:Finset (Fin n)) (f g:Fin n→ℕ) (fit:∀i∈s,f i+g i≤m)
    (cash:(∑ i∈s,g i)≤m*H) :
    ∃ V O:Mat n m, (∀i∈s,(V i).card=f i) ∧
      (∀i∈s,(O i).card=g i ∧ Disjoint (O i) (V i)) ∧
      (∃ z:ℕ,∀t,z≤load s V t ∧ load s V t≤z+1) ∧ (∀t,load s O t≤H) := by
  classical
  obtain ⟨B,bh,bal⟩:=balance (m:=m) s f (fun i h=>by have :=fit i h;omega)
  have take (i:Fin n) : ∃ T:Finset (Fin m),i∈s → T.card=g i ∧ Disjoint T (B i):=by
    by_cases h:i∈s
    · have ok:g i≤((B i)ᶜ).card:=by
        rw [card_compl,Fintype.card_fin,bh i h];have :=fit i h;omega
      obtain ⟨t,d,y⟩:=pick ok
      exact ⟨t,fun _=>⟨y,disjoint_left.mpr (fun _ x=>mem_compl.mp (d x))⟩⟩
    exact ⟨∅,fun v=>(h v).elim⟩
  choose T th using take
  let C:=univ.filter (fun P:Mat n m × Mat n m=>
    (∀i∈s,(P.1 i).card=f i) ∧
    (∀i∈s,(P.2 i).card=g i ∧ Disjoint (P.2 i) (P.1 i)) ∧
    (∀t,load s P.1 t=load s B t))
  have ne:C.Nonempty:=⟨(B,T),mem_filter.mpr ⟨mem_univ _,bh,th,fun _=>rfl⟩⟩
  obtain ⟨⟨V,O⟩,mem,best⟩:=exists_min_image C (fun P=>weight790 s P.2) ne
  obtain ⟨one,two,eq⟩:=(mem_filter.mp mem).2
  dsimp only at one two eq
  obtain ⟨z,bz⟩:=bal
  have vz (t):z≤load s V t ∧ load s V t≤z+1:=by rw [eq];exact bz t
  refine ⟨V,O,one,two,⟨z,vz⟩,fun x=>?_⟩
  by_contra! bad
  have less:∃ y,load s O y<H:=by
    by_contra! h
    have k:(∑ _t:Fin m,H)<∑ t,load s O t:=
      sum_lt_sum (fun t _=>h t) ⟨x,mem_univ x,bad⟩
    rw [sum_const,card_fin,smul_eq_mul,total,
      sum_congr rfl (show ∀i∈s,(O i).card=g i from fun i p=>(two i p).1)] at k
    exact (not_lt.mpr cash) k
  obtain ⟨y,hy⟩:=less
  have diff:load s O y+1<load s O x:=by omega
  obtain ⟨i,hi,hx,ny,W,sz,di,fix⟩:=trade790 (V:=V) (fun k hk=>(two k hk).2)
    diff (by have u:=vz x;have v:=vz y;omega)
  have good:(W,shift789 O i x y)∈C:=by
    refine mem_filter.mpr ⟨mem_univ _,fun k hk=>(sz k).trans (one k hk),?_,fun t=>(fix t).trans (eq t)⟩
    exact fun k hk=>⟨(shiftSize hx ny k).trans (two k hk).1,di k hk⟩
  exact (not_lt.mpr (best _ good)) (decrease790 hi hx ny diff)

theorem scalar791 (s:Finset (Fin n)) (p k:ℕ) (h:k≤s.card*p) :
    ∃ F:Fin n→ℕ,(∀i,F i≤p) ∧ (∑ i∈s,F i)=k:=by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp at h
    exact ⟨fun _=>0,by simp,by simp [h]⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul] at h
    obtain ⟨F,g,w⟩:=ih (k-p) (by omega)
    let G:=Function.update F i (min p k)
    refine ⟨G,fun j=>?_,?_⟩
    · by_cases t:j=i
      · subst j;simp [G]
      rw [show G j=F j from Function.update_of_ne t _ _]
      exact g j
    rw [sum_insert hi,show G i=min p k from Function.update_self ..]
    have u:(∑ j∈s,G j)=k-p:=by
      exact (sum_congr rfl (show ∀j∈s,G j=F j from fun j hj=>Function.update_of_ne
        (by intro e;subst j;contradiction : j≠i) _ _)).trans w
    rw [u];omega

#print axioms equal791
#print axioms scalar791
end RectangularH3.Upper.Move
