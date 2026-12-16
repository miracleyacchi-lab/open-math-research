import SymFrame28

/-! Third vectors with unequal numbers of marked slots. The common
coordinates are identified by cardinality only; exact span statements
are then proved in the same space on both sides. -/
namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {A B T U I J : Type*} [Fintype A] [Fintype B] [Fintype T] [Fintype U]
    [Fintype I] [Fintype J] [DecidableEq U]

theorem order (tag : I → A) (ht : Function.Surjective tag)
    (hc : Fintype.card I=Fintype.card A+Fintype.card T) :
    ∃ E : I ≃ A ⊕ T, ∀ i, tag (E.symm (.inl i))=i := by
  classical
  obtain ⟨e,he⟩ := ht.hasRightInverse
  let _ : Fintype (dropHead e) := Fintype.ofFinite _
  let E := splitHead e he.injective
  have hd : Fintype.card (dropHead e)=Fintype.card T := by
    have hh := Fintype.card_congr E
    rw [Fintype.card_sum] at hh
    omega
  let Q := Fintype.equivOfCardEq hd
  refine ⟨E.trans (Equiv.sumCongr (Equiv.refl _) Q),?_⟩
  intro i
  change tag ((splitHead e he.injective).symm (.inl i))=i
  rw [split_head]
  exact he i

def face (tag : I → A) (E : I ≃ A ⊕ T) (a : A → U) (z : T → U)
    (i : I) : U → ℂ :=
  pAxis (a (tag i)) + (E i).elim (fun _ => 0) (fun t => pAxis (z t))

variable (tag : I → A) (E : I ≃ A ⊕ T) (hE : ∀ i, tag (E.symm (.inl i))=i)
    (a : A → U) (z : T → U)

include hE in
theorem point (i : A) :
    pAxis (a i) ∈ Submodule.span ℂ (Set.range (face tag E a z)) :=
  Submodule.subset_span ⟨E.symm (.inl i),by simp [face,hE]⟩

include hE in
theorem common (t : T) :
    pAxis (z t) ∈ Submodule.span ℂ (Set.range (face tag E a z)) := by
  let L := Submodule.span ℂ (Set.range (face tag E a z))
  have hz : face tag E a z (E.symm (.inr t)) ∈ L := Submodule.subset_span ⟨_,rfl⟩
  simpa only [face,Equiv.apply_symm_apply,Sum.elim_inr,add_sub_cancel_left] using
    L.sub_mem hz (point tag E hE a z (tag (E.symm (.inr t))))

include hE in
theorem quotient (tag' : J → B) (E' : J ≃ B ⊕ T) (b : B → U) (i : J) :
    face tag' E' b z i-pAxis (b (tag' i))∈
      Submodule.span ℂ (Set.range (face tag E a z)) := by
  unfold face
  rw [add_sub_cancel_left]
  cases E' i with
  | inl _ => exact Submodule.zero_mem _
  | inr t => exact common tag E hE a z t

include hE in
theorem ambient (b : B → U) (cov : ∀ i, i∈Set.range a ∨ i∈Set.range b ∨ i∈Set.range z) :
    Submodule.span ℂ (Set.range (face tag E a z) ∪ Set.range (pAxis ∘ b))=⊤ := by
  let F := face tag E a z
  have incl : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F ∪ Set.range (pAxis ∘ b)) :=
    Submodule.span_mono Set.subset_union_left
  apply top_unique
  rw [← p_axis_span (P:=U)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases cov i with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · exact incl (point tag E hE a z j)
  · exact Submodule.subset_span (Or.inr ⟨j,rfl⟩)
  · exact incl (common tag E hE a z j)

#print axioms order
#print axioms quotient
#print axioms ambient
end
end RectangularH3.OneSided.Many.Pair
