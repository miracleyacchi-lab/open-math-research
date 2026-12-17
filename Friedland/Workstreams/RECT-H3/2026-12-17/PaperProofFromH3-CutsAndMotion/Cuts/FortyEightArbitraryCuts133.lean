import FortyEightLastEchelon133
import FortyEightCutRank132
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact ordered-product rank bound for arbitrary coefficient-space
cuts. The proof constructs the last pivots rather than assuming them. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
open Module
noncomputable section

variable {K V : Type*} [Field K] [CommRing V] [Algebra K V]
variable {n q A : ℕ}

/-- Span of the actual products of the cut forms, with no change in the
parent factors or choice of unrelated quotient. -/
def actualCutSpan133 (parent : Fin n → Fin q → V)
    (C : Fin n → Submodule K (Fin q → K)) : Submodule K V :=
  Submodule.span K (Set.range (fun f : ∀ i, C i => ∏ i, ∑ j, (f i).val j • parent i j))

theorem actualCutSpan_finite133 (parent : Fin n → Fin q → V)
    (C : Fin n → Submodule K (Fin q → K)) :
    Module.Finite K (actualCutSpan133 parent C) := by
  let U := Submodule.span K (Set.range (oldProduct132 parent))
  have _ : Module.Finite K U := FiniteDimensional.span_of_finite K (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  unfold actualCutSpan133
  apply Submodule.span_le.mpr
  rintro _ ⟨f,rfl⟩
  change (∏ i, ∑ j, (f i).val j • parent i j) ∈ U
  classical
  rw [Fintype.prod_sum]
  apply Submodule.sum_mem
  intro j _
  have he : (∏ i, (f i).val (j i) • parent i (j i)) =
      (∏ i, (f i).val (j i)) • oldProduct132 parent j := by
    simp only [Algebra.smul_def,Finset.prod_mul_distrib,map_prod,oldProduct132]
  rw [he]
  exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))

/-- This is the exact natural-number counterpart of the paper's
`B' ≥ B_n - B_(n-1) * Σ h'_i`, with the length written as `n+1`.
Only the original low-index parent independence is an input. -/
theorem actual_correlated_cut_bound133
    (parent : Fin (n+1) → Fin q → V)
    (C : Fin (n+1) → Submodule K (Fin q → K))
    (hP : LinearIndependent K
      (fun j : LowIdx132 (n+1) q A => oldProduct132 parent j.val)) :
    (lowChoices132 (n+1) q A).card ≤
      finrank K (actualCutSpan133 parent C) +
        (lowChoices132 n q A).card * ∑ i, (q - finrank K (C i)) := by
  classical
  let B (i : Fin (n+1)) : LastPivots133 (C i) := Classical.choice (lastPivots_exists133 q (C i))
  let missing (i : Fin (n+1)) := (B i).sitesᶜ
  let U := actualCutSpan133 parent C
  let _ : Module.Finite K U := actualCutSpan_finite133 parent C
  have hsurv (j : KeptIdx132 A missing) (i : Fin (n+1)) : j.val i ∈ (B i).sites := by
    have h : j.val i ∉ missing i := (Finset.mem_filter.mp j.property).2 i
    simpa [missing] using h
  have hmem (j : KeptIdx132 A missing) : cutProduct132 parent (fun i => (B i).rows) j.val ∈ U := by
    let f (i : Fin (n+1)) : C i := ⟨(B i).rows (j.val i), (B i).row_mem _ (hsurv j i)⟩
    change cutProduct132 parent (fun i => (B i).rows) j.val ∈ actualCutSpan133 parent C
    unfold actualCutSpan133
    exact Submodule.subset_span ⟨f,rfl⟩
  have hdiag (i : Fin (n+1)) (j : Fin q) (h : j ∉ missing i) : (B i).rows j j ≠ 0 :=
    (B i).row_diag j (by simpa [missing] using h)
  have h := cut_product_rank_loss132 (A:=A) parent missing (fun i => (B i).rows)
    (fun i => (B i).row_tail) hdiag hP U hmem
  have hcount (i : Fin (n+1)) : (missing i).card = q-finrank K (C i) := by
    simp [missing,Finset.card_compl,(B i).card_sites]
  simpa only [hcount] using h

#print axioms actual_correlated_cut_bound133
end
end RectangularH3.FortyEight
