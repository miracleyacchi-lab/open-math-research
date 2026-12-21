import ThirdG7StackedCentre1624
import ThirdG7OriginalCenter1353
import ThirdG9PivotCover1312

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I P Q : Type*} [Field K] [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq P]

/-- Combine the original pivot-coordinate conditions and the original
annihilator equations on a single literal column roster. -/
def g7StackRows (M : Matrix Q I K) (r : P → I) : Matrix (P ⊕ Q) I K :=
  Sum.elim (fun p i => if r p = i then 1 else 0) M

omit [Fintype P] [Fintype Q] [DecidableEq P] in
theorem g7_stack_rows_read (M : Matrix Q I K) (r : P → I) (x : I → K) :
    g7StackRows M r *ᵥ x = Sum.elim (x ∘ r) (M *ᵥ x) := by
  funext j
  cases j with
  | inl p =>
      change (∑ i, (if r p = i then 1 else 0) * x i) = x (r p)
      simp [ite_mul]
  | inr q => rfl

omit [Fintype Q] in
theorem g7_stack_rows_onto (M : Matrix Q I K) (U : Matrix I P K)
    (r : P → I) (hu : (U.submatrix r id).det ≠ 0) (hMU : M * U = 0)
    (hM : Function.Surjective M.mulVec) :
    Function.Surjective (g7StackRows M r).mulVec := by
  intro y
  obtain ⟨x,hx⟩ := g7_literal_stacked_surjective M U r hu hMU hM
    ((fun p => y (.inl p)), (fun q => y (.inr q)))
  have hL : x ∘ r = fun p => y (.inl p) := congrArg Prod.fst hx
  have hR : M *ᵥ x = fun q => y (.inr q) := congrArg Prod.snd hx
  refine ⟨x,?_⟩
  rw [g7_stack_rows_read, hL, hR]
  funext j
  cases j <;> rfl

/-- Produce the invertible stacked minor, rather than assume an auxiliary
pivot for the representative. Its free slots are the complementary ORIGINAL
labels. The only input pivot is the already chosen old centre minor. -/
theorem g7_actual_stacked_pivot (M : Matrix Q I K) (U : Matrix I P K)
    (r : P → I) (hu : (U.submatrix r id).det ≠ 0) (hMU : M * U = 0)
    (hM : Function.Surjective M.mulVec) :
    ∃ (rr : Fin (Fintype.card P + Fintype.card Q) → P ⊕ Q)
      (cc : Fin (Fintype.card P + Fintype.card Q) ↪ I),
      Function.Injective rr ∧ ((g7StackRows M r).submatrix rr cc).det ≠ 0 ∧
      Nonempty ({x // g7StackRows M r *ᵥ x = 0} ≃
        ({j // j ∉ Set.range cc} → K)) := by
  classical
  let N := g7StackRows M r
  have hs : Function.Surjective N.mulVecLin := g7_stack_rows_onto M U r hu hMU hM
  have hn : N.rank = Fintype.card P + Fintype.card Q := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Fintype.card_sum]
  obtain ⟨rr,cc,hr,hc,hdet⟩ := actual_rank_pivot_exists N
  let e : Fin (Fintype.card P + Fintype.card Q) ≃ Fin N.rank := finCongr hn.symm
  let row := rr ∘ e
  let col : Fin (Fintype.card P + Fintype.card Q) ↪ I := ⟨cc ∘ e,hc.comp e.injective⟩
  have hd : (N.submatrix row col).det ≠ 0 := by
    change ((N.submatrix rr cc).submatrix e e).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet
  refine ⟨row,col,hr.comp e.injective,hd,⟨?_⟩⟩
  exact actualOriginalCentreChart N row col col.injective
    (hn.trans (Fintype.card_fin _).symm) hd

#print axioms g7_actual_stacked_pivot
end RectangularH3.ThirdG9
