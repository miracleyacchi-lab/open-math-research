import AxisGraphGalePeriod1338

namespace RectangularH3.AxisGraph
noncomputable section
open scoped BigOperators

/-- Arbitrary prescribed counts give an actual colouring of the real mark
labels; these are only natural-number data, not geometric input. -/
theorem multi_colour_budget_of_counts1338 {a b d t k : ℕ}
    (n D : Fin (d+1)→ℕ) (hn : ∑ g,n g=t)
    (hslots : ∑ g,D g≤b+(a-3))
    (hroom : ∀ g,n g≤D g ∧ 0<D g)
    (hbase : t+Fintype.card {g : Fin (d+1) // n g=0}≤b)
    (hbudget : ∀g,t-n g≤k*(D g+1)) :
    MultiColourBudget1338 a b d t k := by
  classical
  let e : Fin t ≃ Σ g : Fin (d+1),Fin (n g) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_sigma,hn])
  let mark : Fin t→Fin (d+1) := fun i=>(e i).1
  have hcount (g : Fin (d+1)) : MarkCount1338 mark g=n g := by
    let f (j : Fin (n g)) : {i : Fin t // mark i=g} :=
      ⟨e.symm ⟨g,j⟩,by simp [mark]⟩
    have hf : Function.Injective f := by
      intro i j hij
      have h := congrArg (fun z : {i : Fin t // mark i=g} => z.val) hij
      change e.symm ⟨g,i⟩=e.symm ⟨g,j⟩ at h
      exact eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2
    have hg : Function.Surjective f := by
      intro i
      let j : Fin (n g) := i.property ▸ (e i.val).2
      refine ⟨j,?_⟩
      apply Subtype.ext
      change e.symm ⟨g,j⟩=i.val
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Sigma.ext
      · exact i.property.symm
      · change HEq j (e i.val).2
        exact eqRec_heq (φ:=fun g=>Fin (n g)) i.property (e i.val).2
    have h := Fintype.card_congr (Equiv.ofBijective f ⟨hf,hg⟩)
    simpa only [MarkCount1338,Fintype.card_fin] using h.symm
  have he (g : Fin (d+1)) : (¬∃ i,mark i=g)↔n g=0 := by
    constructor
    · intro h
      by_contra! hne
      let j : Fin (n g) := ⟨0,by omega⟩
      exact h ⟨e.symm ⟨g,j⟩,by simp [mark]⟩
    · rintro h ⟨i,hi⟩
      have hp : 0<Fintype.card {j : Fin t // mark j=g} :=
        Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
      change 0<MarkCount1338 mark g at hp
      rw [hcount g] at hp
      omega
  have hc : UnmarkedCount1338 mark=Fintype.card {g : Fin (d+1) // n g=0} := by
    unfold UnmarkedCount1338
    exact Fintype.card_congr (Equiv.subtypeEquivRight he)
  refine ⟨mark,D,hslots,?_,?_,?_⟩
  · intro g
    rw [hcount]
    exact hroom g
  · rw [hc]
    exact hbase
  · intro g
    rw [hcount]
    exact hbudget g
#print axioms multi_colour_budget_of_counts1338
end
end RectangularH3.AxisGraph
