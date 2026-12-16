import SplitTwoResiduals

namespace RectangularH3.Contact
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An actual single active nonterminal label yields a nonzero residual:
give label 2 the third vector (1,1) and all other labels (1,0).
Label 1 supplies the derivative X₂. The ordinary tail telescopes. -/
theorem one_active_residual (X : ℕ → V) (n : ℕ)
    (hend : X (n+3) = 0) (hneq : X 1 ≠ X 2) :
    let rows : V × V :=
      (X 1 - X 2,X 1 - X 2) +
      (∑ k ∈ Finset.range (n+1), (X (k+2) - X (k+3),(0 : V))) -
      (X 1,0)
    rows.1 = 0 ∧ rows.2 ≠ 0 := by
  have ht : (∑ k ∈ Finset.range (n+1), (X (k+2) - X (k+3))) = X 2 := by
    have h := Finset.sum_range_sub' (fun k => X (k+2)) (n+1)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,hend] using h
  change (X 1 - X 2 + (∑ k ∈ Finset.range (n+1), (X (k+2) - X (k+3),(0 : V))).1 -
    X 1 = 0) ∧ _
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.snd_add, Prod.snd_sub]
  simp [ht,sub_ne_zero.mpr hneq]

#print axioms one_active_residual

theorem ordinary_tail_spans (X : ℕ → V) (N : ℕ) (hend : X N = 0)
    (hbasis : Submodule.span K {x | ∃ i < N, X i = x} = ⊤) :
    Submodule.span K {x | ∃ i < N, X i - X (i+1) = x} = ⊤ := by
  let W := Submodule.span K {x | ∃ i < N, X i - X (i+1) = x}
  have hw (i : ℕ) (hi : i ≤ N) : X i ∈ W := by
    induction hi using Nat.decreasingInduction with
    | self => rw [hend]; exact W.zero_mem
    | of_succ j hj ih =>
      have hq : X j - X (j+1) ∈ W := Submodule.subset_span ⟨j,hj,rfl⟩
      have hs := W.add_mem hq ih
      simpa using hs
  apply top_unique
  rw [← hbasis]
  apply Submodule.span_le.mpr
  rintro x ⟨i,hi,he⟩
  rw [← he]
  exact hw i hi.le

#print axioms ordinary_tail_spans
end RectangularH3.Contact
