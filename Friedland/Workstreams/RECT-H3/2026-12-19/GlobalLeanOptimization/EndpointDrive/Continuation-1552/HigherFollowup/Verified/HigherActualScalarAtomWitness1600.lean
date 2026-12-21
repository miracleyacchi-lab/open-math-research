import HigherFixedGaugeRetainedPullback1600

namespace RectangularH3.LowDeficit
open MvPolynomial

/-- Extend the retained scalar witness to the original scalar bank,
without changing a crossed atom or introducing values on a marked
diagonal. The complementary entries are literally zero. -/
theorem higher_actual_scalar_atom_witness1600
    {H I A : Type} {E : ℕ}
    (mark : H ↪ A) (other : I ↪ A)
    (sep : ∀ i h, other i ≠ mark h)
    (R : MvPolynomial (HigherScalarCell1600 H I E) ℂ)
    (s : HigherScalarCell1600 H I E → ℂ) (hs : eval s R ≠ 0) :
    ∃ (atom : HigherScalarCell1600 H I E ↪ (A × H) × Fin E)
      (v : (A × H) × Fin E → ℂ),
      (∀ i h e, atom (.inl (i,h),e) = ((other i,h),e)) ∧
      (∀ (q : HigherCrossCell H) e, atom (.inr q,e) = ((mark q.val.1,q.val.2),e)) ∧
      (∀ h e, v ((mark h,h),e) = 0) ∧ eval v (rename atom R) ≠ 0 := by
  classical
  let f : HigherScalarCell1600 H I E → (A × H) × Fin E := fun (q,e) =>
    match q with
    | .inl (i,h) => ((other i,h),e)
    | .inr q => ((mark q.val.1,q.val.2),e)
  have hf : Function.Injective f := by
    rintro ⟨⟨i,h⟩|q,e⟩ ⟨⟨i',h'⟩|q',e'⟩ ht
    · have h1 : other i = other i' := congrArg (fun p => p.1.1) ht
      have h2 : h = h' := congrArg (fun p => p.1.2) ht
      have h3 : e = e' := congrArg Prod.snd ht
      rw [other.injective h1,h2,h3]
    · exact (sep i q'.val.1 (congrArg (fun p => p.1.1) ht)).elim
    · exact (sep i' q.val.1 (congrArg (fun p => p.1.1) ht).symm).elim
    · have h1 : mark q.val.1 = mark q'.val.1 := congrArg (fun p => p.1.1) ht
      have h2 : q.val.2 = q'.val.2 := congrArg (fun p => p.1.2) ht
      have h3 : e = e' := congrArg Prod.snd ht
      rw [Subtype.ext (Prod.ext (mark.injective h1) h2),h3]
  let e : HigherScalarCell1600 H I E ↪ (A × H) × Fin E := ⟨f,hf⟩
  let v (t : (A × H) × Fin E) : ℂ := if ht : t ∈ Set.range e then s (Classical.choose ht) else 0
  have hDiag (h : H) (k : Fin E) : ((mark h,h),k) ∉ Set.range e := by
    rintro ⟨⟨⟨i,j⟩|q,l⟩,ht⟩
    · exact sep i h (congrArg (fun p => p.1.1) ht)
    · have h1 : mark q.val.1 = mark h := congrArg (fun p => p.1.1) ht
      have h2 : q.val.2 = h := congrArg (fun p => p.1.2) ht
      exact q.property ((mark.injective h1).trans h2.symm)
  refine ⟨e,v,fun _ _ _ => rfl,fun _ _ => rfl,fun h k => dif_neg (hDiag h k),?_⟩
  rw [eval_rename]
  have he : v ∘ e = s := by
    funext j
    have hj : e j ∈ Set.range e := ⟨j,rfl⟩
    change (if ht : e j ∈ Set.range e then s (Classical.choose ht) else 0) = _
    rw [dif_pos hj,e.injective (Classical.choose_spec hj)]
  rwa [he]

#print axioms higher_actual_scalar_atom_witness1600
end RectangularH3.LowDeficit
