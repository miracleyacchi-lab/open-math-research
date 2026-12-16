import Transverse28

/-! Failure forces genuine contact modulo the *entire* radial span.
    The same open works simultaneously for all labels. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

def radialSpan28 (z : TripleMarks28 r a b c → ℂ) :=
  Submodule.span ℂ (Set.range (Radial25 (z ∘ Sum.inl)))

theorem lift_open28 {P : (Marks25 r a b → ℂ) → Prop} (h : Contact.Generic P) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ => P (z ∘ Sum.inl)) := by
  obtain ⟨q,hq,hf⟩ := h
  refine ⟨rename Sum.inl q,?_,?_⟩
  · intro he
    exact hq ((rename_injective _ Sum.inl_injective) (by simpa using he))
  · intro z hz
    apply hf
    simpa only [eval_rename] using hz

theorem full_active28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, ∃ u ∈ jacKernel28 z, component28 z i u ∉ radialSpan28 z) := by
  have ha := hs.first
  have hb := hs.ordered₁
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have h := Contact.generic_forall (fun i => transverse28 i x y (projected_room28 hs))
  apply ((every_label28 hs hfail).and (lift_open28 h)).mono
  intro z hz i
  obtain ⟨u,hu,hne⟩ := hz.1 i
  refine ⟨u,hu,?_⟩
  intro hm
  apply hne
  rw [← hz.2 i]
  exact ⟨⟨(fun k => u (i,Sum.inl k),fun j => u (i,Sum.inr (Sum.inl j))),rfl⟩,hm⟩

theorem true_positive28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      expected a b c < finrank ℂ (trueSpace28 z)) := by
  have hr := expected_pos_lt_product hs
  apply ((full_active28 hs hfail).and (lift_open28 (radial_independent28 hr.2.le))).mono
  intro z hz
  let i : Fin (expected a b c) := ⟨0,hr.1⟩
  obtain ⟨u,hu,hne⟩ := hz.1 i
  have he : radialSpan28 z < trueSpace28 z :=
    lt_of_le_not_ge le_sup_left (fun h => hne (h (true_component28 z i u hu)))
  have hg := Submodule.finrank_lt_finrank_of_lt he
  unfold radialSpan28 at hg
  rwa [finrank_span_eq_card hz.2,Fintype.card_fin] at hg

theorem grid_of_no_motion28 (hs : Strict a b c)
    (h : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∃ i, (jacKernel28 z).map (component28 z i) ≤ radialSpan28 z)) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_complex
  by_contra hf
  obtain ⟨z,⟨i,hi⟩,h'⟩ := (h.and (full_active28 hs hf)).nonempty
  obtain ⟨u,hu,hne⟩ := h' i
  exact hne (hi ⟨u,hu,rfl⟩)

#print axioms full_active28
#print axioms true_positive28
#print axioms grid_of_no_motion28
end
end RectangularH3.FortyEight
