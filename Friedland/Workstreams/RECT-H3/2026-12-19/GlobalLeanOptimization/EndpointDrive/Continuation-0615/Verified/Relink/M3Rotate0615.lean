import M3FiniteCheck0534

namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat
open EarlyTransport46

private theorem next_rotate (i k : Fin 7) :
    finRotate 7 (i+k)=finRotate 7 i+k := by
  revert i k
  decide +kernel

private theorem prev_rotate (i k : Fin 7) :
    (finRotate 7).symm (i+k)=(finRotate 7).symm i+k := by
  revert i k
  decide +kernel

theorem budget_rotate0615 {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A) (k : Fin 7) :
    GroupedBudget0411 7 17 29 (fun i=>M (i+k)) (fun i=>d (i+k))
      (fun i g=>A (i+k) (g+k)) := by
  obtain ⟨hR,hrow,hchunk,hleg,hM,hct,hfull,hclass,hsize,hslot,hX⟩ := h
  have hq (j : Fin n) (g : Fin 7) :
      groupedQuota0411 (fun i=>d (i+k)) (fun i g=>A (i+k) (g+k)) j g=
      groupedQuota0411 d A j (g+k) := by
    unfold groupedQuota0411
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _=>rfl)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←hR]
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _=>rfl)
  · intro i
    change (∑ g,A (i+k) (g+k))=M (i+k)
    rw [←hrow (i+k)]
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _=>rfl)
  · exact fun i g=>hchunk (i+k) (g+k)
  · intro i g hh
    obtain ⟨h1,h2⟩:=hleg (i+k) (g+k) hh
    refine ⟨?_,?_⟩
    · intro he
      exact h1 (by rw [he])
    · intro he
      exact h2 (by rw [next_rotate,he])
  · exact fun g=>hM (g+k)
  · intro g
    simpa only [prev_rotate] using hct (g+k)
  · intro g
    simpa only [prev_rotate] using hfull (g+k)
  · intro i
    simpa only [next_rotate] using hclass (i+k)
  · intro g j hh
    simp only [hq] at hh
    simpa only [prev_rotate] using hsize (g+k) j hh
  · intro g
    simp only [hq]
    simpa only [prev_rotate] using hslot (g+k)
  · intro g
    simp only [hq]
    simpa only [prev_rotate] using hX (g+k)

theorem budget_max_front0615 {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A) :
    ∃ M' : Fin 7→ℕ, ∃ d' : Fin 7→Fin n, ∃ A' : Fin 7→Fin 7→ℕ,
      GroupedBudget0411 7 17 29 M' d' A' ∧ ∀ i,(d' i).val≤(d' 0).val := by
  classical
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image Finset.univ (fun i:Fin 7 => (d i).val) Finset.univ_nonempty
  refine ⟨fun i=>M (i+k),fun i=>d (i+k),fun i g=>A (i+k) (g+k),budget_rotate0615 h k,?_⟩
  intro i
  simpa only [zero_add] using hmax (i+k) (Finset.mem_univ _)

#print axioms budget_max_front0615
end RectangularH3.Backwards107.M3Check0534
