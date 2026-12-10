import ResearchVerification.Friedland.RowRankCharts

/-! Nested independent label selection for step 1 of the original
sharp pair-group incidence proof. First choose a basis from failed
labels, then extend it inside the whole original label family.
Every other failed label is outside the extended basis. This proves
the exact carrier count s-q <= g-h without an independence
assumption about the original list. -/

namespace ResearchVerification.Friedland.SquareH2.GroupBasisSelection

open Set Submodule
open scoped BigOperators

variable {L I : Type} [Fintype L]

structure Selected (v : L → I → ℂ) (S : Finset L) where
  small : Finset L
  large : Finset L
  small_subset : small ⊆ S
  nested : small ⊆ large
  large_indep : LinearIndepOn ℂ v (large : Set L)
  small_span : v '' (S : Set L) ⊆ Submodule.span ℂ (v '' (small : Set L))
  large_span : Set.range v ⊆ Submodule.span ℂ (v '' (large : Set L))
  exact_failed : ∀ i ∈ large, i ∈ S ↔ i ∈ small

/-- Existence of nested actual independent label sets. Repeated
vectors and zero vectors are allowed in the original family. -/
theorem exists_selected (v : L → I → ℂ) (S : Finset L) :
    Nonempty (Selected v S) := by
  classical
  have h0 : LinearIndepOn ℂ v (∅ : Set L) := linearIndepOn_empty ℂ v
  obtain ⟨T,hTS,_,hTspan,hT⟩ :=
    exists_linearIndepOn_extension h0 (Set.empty_subset (S : Set L))
  obtain ⟨U,_,hTU,hUspan,hU⟩ :=
    exists_linearIndepOn_extension hT (Set.subset_univ T)
  let small : Finset L := T.toFinset
  let large : Finset L := U.toFinset
  have hs : (small : Set L)=T := by simp [small]
  have hu : (large : Set L)=U := by simp [large]
  have hex : ∀ i ∈ U, i ∈ (S : Set L) ↔ i ∈ T := by
    intro i hi
    constructor
    · intro hiS
      by_contra hiT
      have hsub : T ⊆ U \ {i} := by
        intro a ha
        refine ⟨hTU ha,?_⟩
        intro ha'
        have he : a=i := Set.mem_singleton_iff.mp ha'
        exact hiT (he ▸ ha)
      have hmem : v i ∈ Submodule.span ℂ (v '' (U \ {i})) :=
        (Submodule.span_mono (Set.image_mono hsub))
          (hTspan ⟨i,hiS,rfl⟩)
      exact (hU.notMem_span hi) hmem
    · intro ht
      exact hTS ht
  refine ⟨⟨small,large,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    apply hTS
    change i ∈ (small : Set L) at hi
    rwa [hs] at hi
  · intro i hi
    change i ∈ (large : Set L)
    rw [hu]
    apply hTU
    change i ∈ (small : Set L) at hi
    rwa [hs] at hi
  · rwa [hu]
  · rwa [hs]
  · rw [hu]
    simpa only [Set.image_univ] using hUspan
  · intro i hi
    change i ∈ (large : Set L) at hi
    rw [hu] at hi
    change i ∈ (S : Set L) ↔ i ∈ (small : Set L)
    rw [hs]
    exact hex i hi

omit [Fintype L] in
theorem small_indep (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) : LinearIndepOn ℂ v (b.small : Set L) :=
  b.large_indep.mono b.nested

/-- The failed labels not in the failed basis all lie outside the
large basis. This is the sharp combinatorial count in step 5. -/
theorem omitted_failed_card (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) :
    S.card-b.small.card ≤ Fintype.card L-b.large.card := by
  classical
  have h : S \ b.small ⊆ Finset.univ \ b.large := by
    intro i hi
    obtain ⟨hiS,hiT⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hiU
    exact hiT ((b.exact_failed i hiU).mp hiS)
  have hc := Finset.card_le_card h
  rw [Finset.card_sdiff_of_subset b.small_subset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hc
  exact hc

omit [Fintype L] in
/-- Coefficients of every original label in the selected large basis. -/
theorem large_coefficients (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) (i : L) :
    ∃ a : b.large → ℂ, ∀ k,
      v i k=∑ l : b.large,a l*v l.val k := by
  classical
  let w : b.large → I → ℂ := fun l => v l.val
  have hr : Set.range w=v '' (b.large : Set L) := by
    ext f
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l.val,l.property,rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨⟨l,hl⟩,rfl⟩
  have hm : v i ∈ Submodule.span ℂ (Set.range w) := by
    rw [hr]
    exact b.large_span (Set.mem_range_self i)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hm
  refine ⟨a,?_⟩
  intro k
  have H := congrFun ha k
  simpa [w] using H.symm

omit [Fintype L] in
/-- Failed labels use only the smaller selected basis. -/
theorem small_coefficients (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) (i : L) (hi : i ∈ S) :
    ∃ a : b.small → ℂ, ∀ k,
      v i k=∑ l : b.small,a l*v l.val k := by
  classical
  let w : b.small → I → ℂ := fun l => v l.val
  have hr : Set.range w=v '' (b.small : Set L) := by
    ext f
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l.val,l.property,rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨⟨l,hl⟩,rfl⟩
  have hm : v i ∈ Submodule.span ℂ (Set.range w) := by
    rw [hr]
    exact b.small_span ⟨i,hi,rfl⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hm
  refine ⟨a,?_⟩
  intro k
  have H := congrFun ha k
  simpa [w] using H.symm

/-- Reindex a finite selected label set by its exact cardinality. -/
noncomputable def labelEquiv (T : Finset L) : Fin T.card ≃ T :=
  Fintype.equivOfCardEq (by simp)

noncomputable def labels (T : Finset L) : Fin T.card ↪ L :=
  ⟨fun i => (labelEquiv T i).val,
    fun _ _ H => (labelEquiv T).injective (Subtype.ext H)⟩

omit [Fintype L] in
theorem labels_range (T : Finset L) :
    Set.range (labels T)= (T : Set L) := by
  ext l
  constructor
  · rintro ⟨i,rfl⟩
    exact (labelEquiv T i).property
  · intro hl
    refine ⟨(labelEquiv T).symm ⟨l,hl⟩,?_⟩
    change ((labelEquiv T) ((labelEquiv T).symm ⟨l,hl⟩)).val=l
    rw [Equiv.apply_symm_apply]

noncomputable def smallToLarge (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) : Fin b.small.card ↪ Fin b.large.card :=
  ⟨fun i => (labelEquiv b.large).symm
      ⟨(labels b.small) i,b.nested (labelEquiv b.small i).property⟩,
    fun _ _ H => (labels b.small).injective
      (congrArg (fun a : b.large => a.val) ((labelEquiv b.large).symm.injective H))⟩

omit [Fintype L] in
theorem smallToLarge_apply (v : L → I → ℂ) (S : Finset L)
    (b : Selected v S) (i : Fin b.small.card) :
    labels b.large (smallToLarge v S b i)=labels b.small i := by
  change ((labelEquiv b.large) ((labelEquiv b.large).symm
    ⟨labels b.small i,b.nested (labelEquiv b.small i).property⟩)).val=labels b.small i
  rw [Equiv.apply_symm_apply]

#print axioms exists_selected
#print axioms omitted_failed_card
#print axioms large_coefficients
#print axioms small_coefficients
#print axioms smallToLarge_apply

end ResearchVerification.Friedland.SquareH2.GroupBasisSelection
