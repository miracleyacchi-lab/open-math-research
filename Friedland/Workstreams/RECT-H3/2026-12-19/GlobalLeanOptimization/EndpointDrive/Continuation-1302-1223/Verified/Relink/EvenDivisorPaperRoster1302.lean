import EvenDivisorPaperPartner1302
namespace RectangularH3.EvenDivisor

/-- Complete the actual retained row roster from the ordered distinct
mark positions of §6.159. Initial constant position and the predecessor
of every mark are held fixed; no relabeling of the t_i occurs. -/
theorem paper_roster_of_marks1302 (k D : ℕ) (hk:0<k)
    (mark : Fin D ↪ Fin (k+2*D))
    (hmin : ∀ j,2≤(mark j).val)
    (hsep : ∀ i j,(mark i).val+1≠(mark j).val) :
    ∃ row : Fin (k+D) ↪ Fin (k+2*D),
      (row ⟨0,by omega⟩).val=0 ∧
      (∀ i j,row i≠mark j) ∧
      (∀ j,(row (predecessor1302 k D j)).val+1=(mark j).val) := by
  classical
  let pred : Fin D→Fin (k+2*D) := fun j=>⟨(mark j).val-1,by omega⟩
  have hpd (j : Fin D) : (pred j).val+1=(mark j).val := by
    have := hmin j
    dsimp [pred]
    omega
  have hpi : Function.Injective pred := by
    intro i j h
    apply mark.injective
    apply Fin.ext
    rw [←hpd i,←hpd j,h]
  have hmp (i j : Fin D) : mark i≠pred j := by
    intro h
    have e:=congrArg Fin.val h
    have hh := hpd j
    exact hsep i j (by omega)
  let out : Fin D ⊕ Fin D → Fin (k+2*D) := Sum.elim mark pred
  have hout : Function.Injective out := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl (mark.injective h)
    · exact (hmp _ _ h).elim
    · exact (hmp _ _ h.symm).elim
    · exact congrArg Sum.inr (hpi h)
  let S := (Set.range out)ᶜ
  have hcard : Fintype.card S=k := by
    change Fintype.card ((Set.range out)ᶜ : Set (Fin (k+2*D)))=k
    rw [Fintype.card_compl_set,←Fintype.card_congr (Equiv.ofInjective out hout)]
    simp; omega
  let z : Fin (k+2*D) := ⟨0,by omega⟩
  have hz : z∈S := by
    change z∉Set.range out
    rintro ⟨j,hj⟩
    cases j with
    | inl i =>
      have e : (mark i).val=0 := congrArg Fin.val hj
      have := hmin i
      omega
    | inr i =>
      have e : (pred i).val=0 := congrArg Fin.val hj
      have := hpd i
      have := hmin i
      omega
  let e0 : Fin k ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let first : Fin k := ⟨0,hk⟩
  let e : Fin k ≃ S := (Equiv.swap first (e0.symm ⟨z,hz⟩)).trans e0
  have he : e first=⟨z,hz⟩ := by simp [e]
  let f : Fin k ⊕ Fin D → Fin (k+2*D) := Sum.elim (fun j=>(e j).val) pred
  have hn (i : Fin k) (j : Fin D ⊕ Fin D) : (e i).val≠out j := by
    intro h
    have hg : (e i).val∈S := (e i).property
    exact hg ⟨j,h.symm⟩
  have hf : Function.Injective f := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (e.injective (Subtype.ext h))
      | inr j => exact (hn i (Sum.inr j) h).elim
    | inr i =>
      cases j with
      | inl j => exact (hn j (Sum.inr i) h.symm).elim
      | inr j => exact congrArg Sum.inr (hpi h)
  let row : Fin (k+D) ↪ Fin (k+2*D) := ⟨f∘finSumFinEquiv.symm,hf.comp finSumFinEquiv.symm.injective⟩
  refine ⟨row,?_,?_,?_⟩
  · have he0 : (⟨0,by omega⟩ : Fin (k+D))=Fin.castAdd D first := rfl
    change (f (finSumFinEquiv.symm ⟨0,by omega⟩)).val=0
    rw [he0,finSumFinEquiv_symm_apply_castAdd]
    change (e first).val.val=0
    rw [he]
  · intro i j
    change f (finSumFinEquiv.symm i)≠mark j
    cases h : finSumFinEquiv.symm i with
    | inl i => exact hn i (Sum.inl j)
    | inr i => exact (hmp j i).symm
  · intro j
    change (f (finSumFinEquiv.symm (predecessor1302 k D j))).val+1=(mark j).val
    rw [show predecessor1302 k D j=Fin.natAdd k j from rfl,finSumFinEquiv_symm_apply_natAdd]
    exact hpd j

#print axioms paper_roster_of_marks1302
end RectangularH3.EvenDivisor
