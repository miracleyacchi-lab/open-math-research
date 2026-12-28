import One635
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 126000
variable {n m H v z G : ℕ} {s : Finset (Fin n)} {V O : Mat n m}
variable {i j : Fin n} {t u : Fin m} {C : Fin m → ℕ}

theorem changeLoad (hi : i∈s) (O : Mat n m) (B : Finset (Fin m)) (t : Fin m) :
    load s (Function.update O i B) t + (if t∈O i then 1 else 0) =
      load s O t + (if t∈B then 1 else 0) := by
  have old:=step (s.erase i) O i (by simp) (O i) t
  have add:=step (s.erase i) O i (by simp) B t
  rw [insert_erase hi,Function.update_eq_self] at old
  rw [insert_erase hi] at add
  omega

def reserve (C : Fin m → ℕ) (v H z G : ℕ) :=
  0<G ∧ ∃ (M : Fin m → ℕ) (D : ℕ), (∀ t,M t≤C t) ∧ (∀ t,M t≤D) ∧
    v*D+(H+z)*G<(∑ t,M t)+(H-1)

/-- A free column either accepts the unfinished row directly or can be
    reached by moving a single entry of another row. -/
theorem outlet (lim : ∀ t,C t≤H)
    (used : ∀ j∈s,(O j).card≤G) (ss : ∀ t,load s V t≤z+1)
    (width : (V i).card+(O i).card≤v)
    (room : reserve C v H z G) (free : load s O t<C t)
    (block : ∀ u, u∉V i → u∉O i → C u≤load s O u) :
    ∃ j∈s, ∃ u, u∈O j ∧ u∉V i ∧ u∉O i ∧ t∉O j ∧ t∉V j := by
  obtain ⟨g,M,D,mc,md,pay⟩:=room
  let bad:=s.filter (fun j=>t∈O j ∨ t∈V j)
  let W:=V i ∪ O i
  have bnd : bad.card≤load s O t+(z+1):=by
    have sub : bad⊆(s.filter (fun j=>t∈O j)) ∪ (s.filter (fun j=>t∈V j)):=by
      intro j hj
      obtain ⟨sj,hj⟩:=mem_filter.mp hj
      exact mem_union.mpr (hj.imp (fun e=>mem_filter.mpr ⟨sj,e⟩) (fun e=>mem_filter.mpr ⟨sj,e⟩))
    have q : bad.card ≤ load s O t + load s V t:=(card_le_card sub).trans (card_union_le ..)
    have :=lim t
    have :=ss t
    omega
  have w : W.card≤v:=(card_union_le ..).trans width
  by_contra! fail
  have saved : load s O t≤load bad O t:=by
    apply card_le_card
    intro j h
    obtain ⟨sj,oj⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sj,.inl oj⟩,oj⟩
  have each : ∀ u,M u+(if u=t then load s O t else 0)≤load bad O u + if u∈W then D else 0:=by
    intro u
    by_cases f : u∈W
    · rw [if_pos f]
      have :=md u
      by_cases e:u=t
      · subst u;rw [if_pos rfl];omega
      rw [if_neg e];omega
    rw [if_neg f,Nat.add_zero]
    have a : u∉V i:=fun h=>f (mem_union.mpr (.inl h))
    have b : u∉O i:=fun h=>f (mem_union.mpr (.inr h))
    have ne : u≠t:=by intro e;subst u;have :=block t a b;omega
    rw [if_neg ne,Nat.add_zero]
    apply (mc u).trans
    apply (block u a b).trans
    apply card_le_card
    intro j hj
    obtain ⟨sj,oj⟩:=mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨sj,?_⟩,oj⟩
    by_cases q:t∈O j
    · exact .inl q
    exact .inr (fail j sj u oj a b q)
  have sum := sum_le_sum (s:=univ) (fun u _=>each u)
  rw [sum_add_distrib,sum_add_distrib,total,show (∑ u:Fin m,if u=t then load s O t else 0)=load s O t by simp,←sum_filter,show univ.filter (fun u=>u∈W)=W by ext;simp,
    sum_const,smul_eq_mul] at sum
  have bound : ∑ j∈bad,(O j).card≤bad.card*G:=by
    simpa using (sum_le_sum (s:=bad) (g:=fun _=>G) (fun j hj=>used _ (mem_filter.mp hj).1))
  have :=Nat.mul_le_mul_right G bnd
  have :=Nat.mul_le_mul_right D w
  have hlim := lim t
  have lt : load s O t≤H-1:=by have :=lim t;omega
  have gain : bad.card*G+(H-1)≤(H+z)*G+load s O t:=by
    have z1:=Nat.mul_le_mul_right (G-1) (show load s O t+1≤H by omega)
    zify [g,show 1≤H by omega] at z1 ⊢
    nlinarith only [z1,Nat.mul_le_mul_right G bnd]
  omega
#print axioms outlet
end RectangularH3.Upper.Move
