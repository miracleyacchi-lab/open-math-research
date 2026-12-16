import SplitOneActiveResidual

namespace RectangularH3.Contact
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def oneActiveRows (X : ℕ → V) (n : ℕ) : Submodule K (V × V) :=
  Submodule.span K ({(X 1,0)} ∪ Set.range (fun i : Fin (n+3) =>
    (X i.val - X (i.val+1), if i.val=1 then X 1-X 2 else 0)))

noncomputable def oneActivePrivate (X : ℕ → V) (n : ℕ) : oneActiveRows (K := K) X n →ₗ[K] V :=
  LinearMap.fst K V V ∘ₗ (oneActiveRows X n).subtype

noncomputable def oneActiveCommon (X : ℕ → V) (n : ℕ) : oneActiveRows (K := K) X n →ₗ[K] V :=
  LinearMap.snd K V V ∘ₗ (oneActiveRows X n).subtype

/-- One active G67 row, with all inactive ordinary rows present.
The literal two-slot rows have private surjectivity and nonzero
common residual, without adding a diagnostic. -/
theorem one_active_block_witness (X : ℕ → V) (n : ℕ)
    (hend : X (n+3) = 0) (hneq : X 1 ≠ X 2)
    (hX : Submodule.span K {x | ∃ i < n+3, X i = x} = ⊤) :
    Function.Surjective (oneActivePrivate (K := K) X n) ∧
      ∃ z : oneActiveRows (K := K) X n,
        oneActivePrivate X n z = 0 ∧ oneActiveCommon X n z ≠ 0 := by
  classical
  let W := oneActiveRows (K := K) X n
  have ho (i : ℕ) (hi : i < n+3) :
      (X i-X (i+1), if i=1 then X 1-X 2 else 0) ∈ W :=
    Submodule.subset_span (Or.inr ⟨⟨i,hi⟩,rfl⟩)
  constructor
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← ordinary_tail_spans X (n+3) hend hX]
    apply Submodule.span_le.mpr
    rintro a ⟨i,hi,rfl⟩
    exact ⟨⟨_,ho i hi⟩,rfl⟩
  · obtain ⟨h₀,h₁⟩ := one_active_residual X n hend hneq
    let z := (X 1-X 2,X 1-X 2) +
      (∑ k ∈ Finset.range (n+1), (X (k+2)-X (k+3),(0 : V))) - (X 1,0)
    have hz : z ∈ W := by
      apply W.sub_mem
      · apply W.add_mem
        · simpa using ho 1 (by omega)
        · apply Submodule.sum_mem
          intro k hk
          have hlt := Finset.mem_range.mp hk
          have hne : k + 2 ≠ 1 := by omega
          simpa [hne,Nat.add_assoc] using ho (k+2) (by omega)
      · exact Submodule.subset_span (Or.inl rfl)
    exact ⟨⟨z,hz⟩,h₀,h₁⟩

#print axioms one_active_block_witness
end RectangularH3.Contact
