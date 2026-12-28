import Shift649
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 124000
variable {n m H v z G : ℕ} {s : Finset (Fin n)} {V O : Mat n m}
variable {i j : Fin n} {t u : Fin m} {C : Fin m → ℕ}

theorem makeSpace (cap : ∀ t,load s O t≤C t) (lim : ∀ t,C t≤H)
    (used : ∀ j∈s,(O j).card≤G) (ss : ∀ t,load s V t≤z+1)
    (dis : ∀ j∈s,Disjoint (O j) (V j)) (width : (V i).card+(O i).card≤v)
    (room : reserve C v H z G) (free : load s O t<C t) :
    ∃ B:Mat n m, (∀ j∈s,(B j).card=(O j).card ∧ Disjoint (B j) (V j)) ∧
      (∀ u,load s B u≤C u) ∧ ∃ u,u∉V i ∧ u∉B i ∧ load s B u<C u := by
  by_cases hit:∃ u,u∉V i ∧ u∉O i ∧ load s O u<C u
  · exact ⟨O,fun j hj=>⟨rfl,dis j hj⟩,cap,hit⟩
  push Not at hit
  obtain ⟨j,hj,u,uj,ui,oi,tj,nj⟩:=outlet lim used ss width room free hit
  have ne : i≠j:=by intro e;subst j; contradiction
  have tu : t≠u:=by intro e;subst u; contradiction
  let E:=insert t ((O j).erase u)
  let B:=Function.update O j E
  have hold : ∀ w,load s B w≤C w ∧ (w=u → load s B w<C w):=by
    intro w
    have v:=changeLoad hj O E w
    change load s B w + _ = _ at v
    have q:=cap w
    by_cases a:w=t
    · subst w
      rw [if_neg tj,if_pos (show t∈E from mem_insert_self ..)] at v
      omega
    by_cases b:w=u
    · subst w
      rw [if_pos uj,if_neg (show u∉E by simp [E,Ne.symm tu])] at v
      omega
    have iff : w∈E ↔ w∈O j:=by simp [E,a,b]
    rw [if_congr iff rfl rfl] at v
    omega
  refine ⟨B,?_,fun w=>(hold w).1,u,ui,?_,(hold u).2 rfl⟩
  · intro k hk
    by_cases kj:k=j
    · subst k;unfold B
      rw [Function.update_self]
      refine ⟨?_,disjoint_left.mpr ?_⟩
      · unfold E
        rw [card_insert_of_notMem (by simp [tj]),card_erase_add_one uj]
      intro x hx h
      rcases mem_insert.mp hx with e|e
      · exact nj (e ▸ h)
      exact disjoint_left.mp (dis j hj) (mem_erase.mp e).2 h
    unfold B
    rw [Function.update_of_ne kj]
    exact ⟨rfl,dis k hk⟩
  unfold B;rw [Function.update_of_ne ne];exact oi
#print axioms makeSpace
end RectangularH3.Upper.Move
