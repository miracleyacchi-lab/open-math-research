import Trade789
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 125000
variable {n m:ℕ} {s:Finset (Fin n)} {V O:Mat n m} {x y:Fin m} {i j:Fin n}

theorem trade790 (dis:∀k∈s,Disjoint (O k) (V k))
    (gap:load s O y+1<load s O x) (near:load s V y≤load s V x+1) :
    ∃ i∈s, x∈O i ∧ y∉O i ∧ ∃ W:Mat n m, (∀k,(W k).card=(V k).card) ∧
      (∀k∈s,Disjoint (shift789 O i x y k) (W k)) ∧ (∀t,load s W t=load s V t) := by
  by_cases d:∃ k∈s, x∈O k ∧ y∉O k ∧ y∉V k
  · obtain ⟨k,h,p,q,r⟩:=d
    exact ⟨k,h,p,q,V,fun _=>rfl,replace789 h dis p q r,fun _=>rfl⟩
  have oi:∃ i∈s,x∈O i ∧ y∉O i:=by
    by_contra! h
    have p:load s O x≤load s O y:=
      card_le_card (fun k t=>mem_filter.mpr ⟨(mem_filter.mp t).1,h k (mem_filter.mp t).1 (mem_filter.mp t).2⟩)
    omega
  obtain ⟨i,hi,hx,ny⟩:=oi
  have v:y∈V i:=by by_contra t;exact d ⟨i,hi,hx,ny,t⟩
  have card (t:Fin m):
      (s.filter (fun k=>t∈O k ∨ t∈V k)).card=load s O t+load s V t:=by
    rw [filter_or,card_union_of_disjoint]
    · rfl
    exact disjoint_left.mpr fun k u w=>disjoint_left.mp (dis k (mem_filter.mp u).1)
      (mem_filter.mp u).2 (mem_filter.mp w).2
  have jo:∃j∈s, (x∈O j ∨ x∈V j) ∧ y∉O j ∧ y∉V j:=by
    by_contra! h
    have u:(s.filter (fun k=>x∈O k ∨ x∈V k))⊆s.filter (fun k=>y∈O k ∨ y∈V k):=by
      intro k hk
      obtain ⟨t,p⟩:=mem_filter.mp hk
      exact mem_filter.mpr ⟨t,or_iff_not_imp_left.mpr (h k t p)⟩
    have z:=card_le_card u
    rw [card,card] at z
    omega
  obtain ⟨j,hj,l,r,q⟩:=jo
  have w:=l.resolve_left (fun e=>d ⟨j,hj,e,r,q⟩)
  exact ⟨i,hi,hx,ny,double789 hi hj dis hx ny v w q r⟩

def weight790 (s:Finset (Fin n)) (O:Mat n m):ℕ:=
  ∑ t,(load s O t)^2

theorem decrease790 (hi:i∈s) (hx:x∈O i) (ny:y∉O i) (gap:load s O y+1<load s O x) :
    weight790 s (shift789 O i x y)<weight790 s O := by
  have ne:x≠y:=by rintro rfl;omega
  let P:=shift789 O i x y
  have one:=shiftLoad hi hx ny x
  have two:=shiftLoad hi hx ny y
  rw [if_pos rfl,if_neg ne,add_zero] at one
  rw [if_neg ne.symm,if_pos rfl,add_zero] at two
  have save:(load s P y)^2+(load s P x)^2<(load s O y)^2+(load s O x)^2:=by
    unfold P
    rw [two,←one]
    rw [←one] at gap
    nlinarith only [gap]
  have yy:y∈univ.erase x:=mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have same:(∑ t∈(univ.erase x).erase y,(load s P t)^2)=
      ∑ t∈(univ.erase x).erase y,(load s O t)^2:=by
    apply sum_congr rfl
    intro t ht
    obtain ⟨a,b⟩:=mem_erase.mp ht
    have u:=shiftLoad hi hx ny t
    rw [if_neg (mem_erase.mp b).1,if_neg a,add_zero,add_zero] at u
    rw [show P=shift789 O i x y from rfl,u]
  unfold weight790
  rw [←sum_erase_add _ _ (mem_univ x),←sum_erase_add _ _ yy]
  conv_rhs => rw [←sum_erase_add _ _ (mem_univ x),←sum_erase_add _ _ yy]
  change (∑ t∈(univ.erase x).erase y,(load s P t)^2)+(load s P y)^2+(load s P x)^2<_
  omega
#print axioms trade790
#print axioms decrease790
end RectangularH3.Upper.Move
