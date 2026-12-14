import SeparateDonors
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Function
noncomputable section
set_option maxHeartbeats 2300000
variable {X I N S : Type} [Fintype X] [Fintype I] [Fintype N] [Fintype S]

/-- Place the prescribed unowned labels and the shared labels without
any accidental coincidence. This gives the exact shared locus. -/
theorem fill_labels (sel : I ↪ X) (r : S ↪ N)
    (cap : Fintype.card I + Fintype.card S ≤ Fintype.card X)
    (right : N → ℂ) (hr : Injective right) (hr0 : ∀ n,right n≠0)
    (u : Fin 2 ⊕ I → ℂ) (hu : Injective u) (hu0 : ∀ i,u i ≠ 0)
    (avoid : ∀ n i,right n ≠ u i) :
    ∃ (w : X → ℂ) (share : S ↪ X),
      Injective w ∧ (∀ x,w x ≠ 0) ∧ (∀ x i,w x ≠ u (.inl i)) ∧
      (∀ i,w (sel i) = u (.inr i)) ∧
      (∀ x n,w x=right n ↔ ∃ s,share s=x ∧ r s=n) := by
  classical
  have size : Fintype.card S ≤ Fintype.card ↥(Set.range sel)ᶜ := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective sel.injective]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le size
  let share : S ↪ X := ⟨fun s => (emb s).1,fun _ _ h => emb.injective (Subtype.ext h)⟩
  have hdis (i : I) (s : S) : sel i ≠ share s :=
    fun h => (emb s).2 ⟨i,h⟩
  let e : I ⊕ S → X := Sum.elim sel share
  have he : Injective e := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (sel.injective h)
    · exact (hdis i j h).elim
    · exact (hdis j i h.symm).elim
    · exact congrArg Sum.inr (share.injective h)
  let v : I ⊕ S → ℂ := Sum.elim (fun i => u (.inr i)) (fun s => right (r s))
  have hv : Injective v := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Sum.inr.inj (hu h))
    · exact (avoid (r j) (.inr i) h.symm).elim
    · exact (avoid (r i) (.inr j) h).elim
    · exact congrArg Sum.inr (r.injective (hr h))
  let bad := ({0} : Set ℂ) ∪ Set.range right ∪ Set.range u
  have hb : bad.Finite := ((Set.finite_singleton _).union
    (Set.finite_range right)).union (Set.finite_range u)
  let avoidAll := hb.infinite_compl.natEmbedding badᶜ
  let new : X → ℂ := fun x => (avoidAll (Fintype.equivFin X x).val).1
  have hn (x : X) : new x ∉ bad := (avoidAll (Fintype.equivFin X x).val).2
  have hi : Injective new := fun _ _ h => (Fintype.equivFin X).injective
    (Fin.ext (avoidAll.injective (Subtype.ext h)))
  have hvb (i : I ⊕ S) : v i ∈ bad := by
    cases i with
    | inl i => exact Or.inr ⟨.inr i,rfl⟩
    | inr s => exact Or.inl (Or.inr ⟨r s,rfl⟩)
  let w := extend e v new
  have loc (x : X) : (∃ i,e i=x ∧ w x=v i) ∨ (w x=new x ∧ x ∉ Set.range e) := by
    by_cases hx : ∃ i,e i=x
    · obtain ⟨i,rfl⟩ := hx
      exact .inl ⟨i,rfl,he.extend_apply _ _ _⟩
    exact .inr ⟨extend_apply' _ _ x hx,hx⟩
  refine ⟨w,share,?_,?_,?_,fun i => he.extend_apply v new (.inl i),?_⟩
  · intro x y eq
    rcases loc x with ⟨i,rfl,hx⟩|⟨hx,_⟩ <;>
      rcases loc y with ⟨j,rfl,hy⟩|⟨hy,_⟩ <;> rw [hx,hy] at eq
    · exact congrArg e (hv eq)
    · exact (hn y (eq ▸ hvb i)).elim
    · exact (hn x (eq.symm ▸ hvb j)).elim
    · exact hi eq
  · intro x
    rcases loc x with ⟨i,_,hx⟩|⟨hx,_⟩ <;> rw [hx]
    · cases i with
      | inl i => exact hu0 (.inr i)
      | inr s => exact hr0 (r s)
    · exact fun h => hn x (Or.inl (Or.inl h))
  · intro x i
    rcases loc x with ⟨j,_,hx⟩|⟨hx,_⟩ <;> rw [hx]
    · cases j with
      | inl j => exact hu.ne (show (Sum.inr j : Fin 2 ⊕ I) ≠ .inl i by simp)
      | inr s => exact avoid _ _
    · exact fun h => hn x (Or.inr ⟨.inl i,h.symm⟩)
  · intro x n
    constructor
    · intro eq
      rcases loc x with ⟨i,h,hx⟩|⟨hx,_⟩ <;> rw [hx] at eq
      · cases i with
        | inl i => exact (avoid n (.inr i) eq.symm).elim
        | inr s => exact ⟨s,h,hr eq⟩
      exact (hn x (Or.inl (Or.inr ⟨n,eq.symm⟩))).elim
    · rintro ⟨s,rfl,rfl⟩
      exact he.extend_apply v new (.inr s)
#print axioms fill_labels
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
