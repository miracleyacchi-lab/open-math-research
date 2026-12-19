import G29Block01RosterAudit

namespace RectangularH3.External.G29

/-- Explicit witness contract for literal Sparse/Wide column membership.
The pair uses real Fin indices; ordered star uses the exact source roster
entry, not a default direction. -/
theorem validatePoint01_readback {p : Nat × Nat × List Nat}
    (h : validatePoint01 p = true) :
    ∃ (i j : Fin 608), i.val = p.1 ∧ j.val = p.2.1 ∧
      ((i = j ∧ (p.2.2 = [0] ∨ p.2.2 = [1])) ∨
       (i ≠ j ∧ owner i = owner j ∧
          (p.2.2 = [0] ∨ p.2.2 = [1] ∨ p.2.2 = [0,1]) ∧
          ∃ g w d, (g,w,d) ∈ starRoster01 ∧ p.2.2 = d ∧
            min i.val j.val = endExclusive g - (w+1) ∧
            endExclusive g - (w+1) < max i.val j.val ∧
            max i.val j.val < endExclusive g)) := by
  have hi : p.1 < 608 := by
    by_contra hn
    simp [validatePoint01,hn] at h
  have hj : p.2.1 < 608 := by
    by_contra hn
    simp [validatePoint01,hi,hn] at h
  let i : Fin 608 := ⟨p.1,hi⟩
  let j : Fin 608 := ⟨p.2.1,hj⟩
  refine ⟨i,j,rfl,rfl,?_⟩
  by_cases e : i=j
  · apply Or.inl
    refine ⟨e,of_decide_eq_true ?_⟩
    simpa only [validatePoint01,dif_pos hi,dif_pos hj,if_pos e,i,j] using h
  · apply Or.inr
    have k : (decide (owner i = owner j ∧
        (p.2.2=[0] ∨ p.2.2=[1] ∨ p.2.2=[0,1])) &&
          starRoster01.any (fun (g,w,d) =>
            decide (p.2.2=d ∧ min p.1 p.2.1 = endExclusive g-(w+1) ∧
              endExclusive g-(w+1) < max p.1 p.2.1 ∧
              max p.1 p.2.1 < endExclusive g))) = true := by
      simpa only [validatePoint01,dif_pos hi,dif_pos hj,if_neg e,i,j] using h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp k
    have a := of_decide_eq_true ha
    refine ⟨e,a.1,a.2,?_⟩
    obtain ⟨⟨g,w,d⟩,hm,hc⟩ := List.any_eq_true.mp hb
    exact ⟨g,w,d,hm,of_decide_eq_true hc⟩

#print axioms validatePoint01_readback
end RectangularH3.External.G29
