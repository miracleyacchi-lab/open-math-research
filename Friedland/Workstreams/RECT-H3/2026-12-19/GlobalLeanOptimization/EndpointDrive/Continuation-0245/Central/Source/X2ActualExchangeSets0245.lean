import X2ActualCountFibres0245

namespace RectangularH3.X2
open RectangularH3.X1

variable {G : Type*} {B : G→Type*} [Fintype G] [DecidableEq G]
variable [∀u,Fintype (B u)] [DecidableEq (rawBasic0134 (B:=B))]

omit [DecidableEq G] in
private theorem actual_basic_fibre_pack0245 (c : ∀u,Finset (B u)) (u : G) :
    actualBasicFibre0245 (packBasicSelections0203 c) u=c u := by
  ext b
  rw [actualBasicFibre0245,Finset.mem_filter,packBasicSelections0203,Finset.mem_sigma]
  simp only [Finset.mem_univ,true_and]

omit [Fintype G] [∀u,Fintype (B u)] in
private theorem actual_owner_count_insert0245 (s : Finset (rawBasic0134 (B:=B)))
    (l : rawBasic0134 (B:=B)) (hl : l∉s) :
    ownerCounts0113 Sigma.fst (insert l s) =
      Function.update (ownerCounts0113 Sigma.fst s) l.1 (ownerCounts0113 Sigma.fst s l.1+1) := by
  funext u
  by_cases he : l.1=u
  · subst u
    rw [Function.update_self]
    unfold ownerCounts0113
    rw [Finset.filter_insert,if_pos rfl, Finset.card_insert_of_notMem
      (fun h => hl (Finset.mem_filter.mp h).1)]
  · rw [Function.update_of_ne (Ne.symm he)]
    unfold ownerCounts0113
    rw [Finset.filter_insert,if_neg he]

/-- Two original labels of the same owner give the adjacent count
exchange inside the same original roster, with no artificial labels. -/
theorem actual_roster_exchange0245
    (roster : Finset (rawBasic0134 (B:=B))) (x : G→ℕ) (u : G) (a : ℕ)
    (h : ∀ v,Function.update x u (a+2) v≤ownerCounts0113 Sigma.fst roster v) :
    ∃ (s : Finset (rawBasic0134 (B:=B))) (l m : rawBasic0134 (B:=B)),
      s⊆roster ∧ l∈roster ∧ m∈roster ∧ l∉s ∧ m∉s ∧ l≠m ∧
      ownerCounts0113 Sigma.fst s=Function.update x u a ∧
      ownerCounts0113 Sigma.fst (insert l s)=Function.update x u (a+1) ∧
      ownerCounts0113 Sigma.fst (insert m s)=Function.update x u (a+1) ∧
      ownerCounts0113 Sigma.fst (insert l (insert m s))=Function.update x u (a+2) := by
  classical
  let pool := actualBasicFibre0245 roster
  have h' (v : G) : Function.update x u a v≤(pool v).card := by
    rw [show (pool v).card=ownerCounts0113 Sigma.fst roster v from card_actual_basic_fibre0245 _ _]
    by_cases hv : v=u
    · subst v
      simpa using le_trans (show a≤a+2 by omega) (by simpa using h u)
    · simpa [Function.update_of_ne hv] using h v
  choose c hc hcard using fun v => Finset.exists_subset_card_eq (h' v)
  have hsz : a+2≤(pool u).card := by
    rw [show (pool u).card=ownerCounts0113 Sigma.fst roster u from card_actual_basic_fibre0245 _ _]
    simpa using h u
  have hmore : 1<((pool u)\(c u)).card := by
    rw [Finset.card_sdiff_of_subset (hc u),hcard u,Function.update_self]
    omega
  obtain ⟨b,hb,b',hb',hne⟩ := Finset.one_lt_card.mp hmore
  let s := packBasicSelections0203 c
  let l : rawBasic0134 (B:=B) := ⟨u,b⟩
  let m : rawBasic0134 (B:=B) := ⟨u,b'⟩
  have hs : s⊆roster := by
    rw [← pack_actual_basic_fibres0245 roster]
    exact Finset.sigma_mono le_rfl hc
  have hbl : l∈roster := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
  have hbm : m∈roster := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb').1).2
  have hl : l∉s := by
    have he := (Finset.mem_sdiff.mp hb).2
    simpa [s,l,packBasicSelections0203,Finset.mem_sigma] using he
  have hm : m∉s := by
    have he := (Finset.mem_sdiff.mp hb').2
    simpa [s,m,packBasicSelections0203,Finset.mem_sigma] using he
  have hlm : l≠m := by simpa [l,m] using hne
  have hbase : ownerCounts0113 Sigma.fst s = Function.update x u a := by
    funext v
    rw [← card_actual_basic_fibre0245,show actualBasicFibre0245 s v=c v from actual_basic_fibre_pack0245 c v]
    exact hcard v
  have hstep (q : rawBasic0134 (B:=B)) (hq : q.1=u) (hqn : q∉s) :
      ownerCounts0113 Sigma.fst (insert q s)=Function.update x u (a+1) := by
    rw [actual_owner_count_insert0245 s q hqn,hbase,hq,Function.update_self,Function.update_idem]
  refine ⟨s,l,m,hs,hbl,hbm,hl,hm,hlm,hbase,hstep l rfl hl,hstep m rfl hm,?_⟩
  rw [actual_owner_count_insert0245 _ l (by simp [hlm,hl]),hstep m rfl hm]
  change Function.update (Function.update x u (a+1)) u
    (Function.update x u (a+1) u+1)=_
  rw [Function.update_self,Function.update_idem]

#print axioms actual_roster_exchange0245
end RectangularH3.X2
