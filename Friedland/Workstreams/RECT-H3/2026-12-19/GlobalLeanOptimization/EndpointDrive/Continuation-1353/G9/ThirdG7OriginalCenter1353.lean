import ThirdG7CenterKernel1353

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J P : Type*}
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

noncomputable def centrePivotPartition (c : P → J) (hc : Function.Injective c) :
    P ⊕ {j // j ∉ Set.range c} ≃ J := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective c hc) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range c))

omit [Fintype J] [DecidableEq P] in
theorem centrePivotPartition_read (c : P → J) (hc : Function.Injective c) (p : P) :
    centrePivotPartition c hc (.inl p) = c p := by
  classical
  simp [centrePivotPartition]; rfl

/-- Full original-label chart; the remaining coordinates are precisely the
complement of the chosen pivot columns, not a fresh roster. -/
noncomputable def actualOriginalCentreChart (M : Matrix I J K) (r : P → I)
    (c : P → J) (hc : Function.Injective c)
    (hr : M.rank = Fintype.card P) (hd : (M.submatrix r c).det ≠ 0) :
    {y // M *ᵥ y = 0} ≃ ({j // j ∉ Set.range c} → K) := by
  classical
  let e := centrePivotPartition c hc
  let N := M.submatrix id e
  have hn : N.rank = Fintype.card P :=
    (Matrix.rank_submatrix M (Equiv.refl I) e).trans hr
  have hN : N.submatrix r Sum.inl = M.submatrix r c := by
    ext i j
    change M (r i) (e (.inl j)) = M (r i) (c j)
    rw [centrePivotPartition_read]
  have hnd : (N.submatrix r Sum.inl).det ≠ 0 := by simpa only [hN] using hd
  let f : {y // M *ᵥ y = 0} ≃ {z // N *ᵥ z = 0} :=
    { toFun := fun y => ⟨y.val ∘ e, by
        change M.submatrix id e *ᵥ (y.val ∘ e) = 0
        rw [Matrix.submatrix_mulVec_equiv]
        have he : (y.val ∘ e) ∘ e.symm = y.val := by funext j; simp
        rw [he, y.property]; rfl
        ⟩
      invFun := fun z => ⟨z.val ∘ e.symm, by
        have hh := z.property
        change M.submatrix id e *ᵥ z.val = 0 at hh
        rw [Matrix.submatrix_mulVec_equiv] at hh
        exact hh⟩
      left_inv := fun y => Subtype.ext (funext fun j => by simp)
      right_inv := fun z => Subtype.ext (funext fun j => by simp) }
  exact f.trans (centreKernelChart N r hn hnd)

omit [DecidableEq P] in
/-- Cardinal count of the literal complementary coordinates. -/
theorem original_centre_free_slots (c : P ↪ J) [DecidablePred (· ∈ Set.range c)] :
    Fintype.card {j // j ∉ Set.range c} = Fintype.card J - Fintype.card P := by
  rw [Fintype.card_subtype_compl, Fintype.card_range c]

#print axioms actualOriginalCentreChart
#print axioms original_centre_free_slots
end RectangularH3.ThirdG9
