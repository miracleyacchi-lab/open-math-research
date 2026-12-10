import ResearchVerification.Friedland.SquareH2.GroupBasisSelection

/-! Actual deficient-row witnesses for the sequential three-plane
group proof. Extend a basis of the old row span inside the
old-plus-new family, using exactly the rank increment many new
rows. If the increment is smaller than the number of new rows,
an omitted new row is expressed using ALL old rows and only the
selected new rows. This count, not the full new row count, is
needed for the sharp triple incidence budget. -/

namespace ResearchVerification.Friedland.SquareH2.RowSpanIncrement

open GroupBasisSelection
open scoped BigOperators

variable {O N I : Type}

def oldSpan (v : O → I → ℂ) : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range v)

def totalSpan (v : O → I → ℂ) (w : N → I → ℂ) :
    Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range (Sum.elim v w))

noncomputable def increment [Fintype I] (v : O → I → ℂ)
    (w : N → I → ℂ) : ℕ :=
  Module.finrank ℂ (totalSpan v w)-Module.finrank ℂ (oldSpan v)

theorem old_le_total (v : O → I → ℂ) (w : N → I → ℂ) :
    oldSpan v ≤ totalSpan v w := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

theorem span_finset_card [Fintype I] {T : Type}
    (v : T → I → ℂ) (S : Finset T)
    (h : LinearIndepOn ℂ v (S : Set T)) :
    Module.finrank ℂ (Submodule.span ℂ (v '' (S : Set T)))=S.card := by
  classical
  have he : Set.range (fun t : S => v t.val)=v '' (S : Set T) := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
  have hi : LinearIndependent ℂ (fun t : S => v t.val) := h
  rw [← he,finrank_span_eq_card hi,Fintype.card_coe]

/-- There is a selected subset of new rows of exactly the rank
increment, and the old rows together with it span every new row. -/
theorem exists_new_basis [Fintype O] [Fintype N] [Fintype I]
    (v : O → I → ℂ) (w : N → I → ℂ) :
    ∃ S : Finset N,S.card=increment v w ∧
      ∀ n : N,w n ∈ Submodule.span ℂ
        (Set.range (Sum.elim v (fun j : S => w j.val))) := by
  classical
  let f : O ⊕ N → I → ℂ := Sum.elim v w
  let A : Finset (O ⊕ N) := Finset.univ.map
    ⟨Sum.inl,Sum.inl_injective⟩
  have hA (t : O ⊕ N) : t ∈ A ↔ ∃ o : O,t=Sum.inl o := by
    cases t with
    | inl o => simp [A]
    | inr n => simp [A]
  obtain ⟨b⟩ := exists_selected f A
  have hAv : f '' (A : Set (O ⊕ N))=Set.range v := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨o,rfl⟩ := (hA t).mp ht
      exact ⟨o,rfl⟩
    · rintro ⟨o,rfl⟩
      exact ⟨.inl o,(hA (.inl o)).mpr ⟨o,rfl⟩,rfl⟩
  have hs : Submodule.span ℂ (f '' (b.small : Set (O ⊕ N)))=oldSpan v := by
    unfold oldSpan
    rw [← hAv]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono b.small_subset)
    · exact Submodule.span_le.mpr b.small_span
  have hl : Submodule.span ℂ (f '' (b.large : Set (O ⊕ N)))=totalSpan v w := by
    unfold totalSpan
    change _=Submodule.span ℂ (Set.range f)
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨t,_,rfl⟩
      exact Set.mem_range_self t
    · exact Submodule.span_le.mpr b.large_span
  have hsmall := span_finset_card f b.small (small_indep f A b)
  have hlarge := span_finset_card f b.large b.large_indep
  rw [hs] at hsmall
  rw [hl] at hlarge
  let S : Finset N := Finset.univ.filter (fun n => Sum.inr n ∈ b.large)
  have hS (n : N) : n ∈ S ↔ Sum.inr n ∈ b.large := by simp [S]
  have hno (n : N) : Sum.inr n ∉ b.small := by
    intro H
    have HH := (hA (.inr n)).mp (b.small_subset H)
    rcases HH with ⟨o,ho⟩
    cases ho
  let T := b.large \ b.small
  let e : S ≃ T := {
    toFun := fun n => ⟨.inr n.val,Finset.mem_sdiff.mpr
      ⟨(hS n.val).mp n.property,hno n.val⟩⟩
    invFun := fun t => by
      rcases ht : t.val with o|n
      · exfalso
        have H := Finset.mem_sdiff.mp t.property
        exact H.2 ((b.exact_failed t.val H.1).mp
          ((hA t.val).mpr ⟨o,ht⟩))
      · exact ⟨n,(hS n).mpr (ht ▸ (Finset.mem_sdiff.mp t.property).1)⟩
    left_inv := by
      intro n
      apply Subtype.ext
      simp
    right_inv := by
      intro t
      apply Subtype.ext
      rcases ht : t.val with o|n
      · have H := Finset.mem_sdiff.mp t.property
        exact False.elim (H.2 ((b.exact_failed t.val H.1).mp
          ((hA t.val).mpr ⟨o,ht⟩)))
      · simp [ht] }
  have hc : S.card=T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hT : T.card=b.large.card-b.small.card :=
    Finset.card_sdiff_of_subset b.nested
  refine ⟨S,?_,?_⟩
  · rw [hc,hT,← hsmall,← hlarge]
    rfl
  · intro n
    let F : O ⊕ S → I → ℂ := Sum.elim v (fun j => w j.val)
    have hsub : f '' (b.large : Set (O ⊕ N)) ⊆ Set.range F := by
      rintro _ ⟨t,ht,rfl⟩
      cases t with
      | inl o => exact ⟨.inl o,rfl⟩
      | inr j => exact ⟨.inr ⟨j,(hS j).mpr ht⟩,rfl⟩
    apply Submodule.span_mono hsub
    rw [hl]
    exact Submodule.subset_span ⟨.inr n,rfl⟩

/-- The literal omitted row relation uses at most the old row count
plus the actual increment many coefficients. -/
theorem deficient_relation [Fintype O] [Fintype N] [Fintype I]
    (v : O → I → ℂ) (w : N → I → ℂ)
    (hd : increment v w < Fintype.card N) :
    ∃ (S : Finset N) (k : N),S.card=increment v w ∧ k ∉ S ∧
      ∃ (a : O → ℂ) (b : S → ℂ),
        w k=fun i => (∑ o,a o*v o i)+∑ j : S,b j*w j.val i := by
  classical
  obtain ⟨S,hS,hspan⟩ := exists_new_basis v w
  have hmissing : ∃ k : N,k ∉ S := by
    by_contra! h
    have he : S=Finset.univ := Finset.eq_univ_of_forall h
    rw [← hS,he,Finset.card_univ] at hd
    omega
  obtain ⟨k,hk⟩ := hmissing
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp (hspan k)
  refine ⟨S,k,hS,hk,fun o => f (.inl o),fun j => f (.inr j),?_⟩
  funext i
  have H := congrFun hf i
  simpa [Fintype.sum_sum_type] using H.symm

theorem increment_le [Fintype O] [Fintype N] [Fintype I]
    (v : O → I → ℂ) (w : N → I → ℂ) :
    increment v w ≤ Fintype.card N := by
  obtain ⟨S,hS,_⟩ := exists_new_basis v w
  rw [← hS]
  exact Finset.card_le_univ _

#print axioms exists_new_basis
#print axioms deficient_relation
#print axioms increment_le

end ResearchVerification.Friedland.SquareH2.RowSpanIncrement
