import ResearchVerification.Friedland.RectH2.LagrangeRightChart
import ResearchVerification.Friedland.RectH2.SupportDimension

/-! Faithful to the common-support symmetry step in the original
RECT-H2 proof (206ad431 §3.2 and 2c864453 §5). Permute the actual
nodes and weights together, rather than treating inverse entries as
independent variables. -/
namespace ResearchVerification.Friedland.RectH2.RightChartPermutation

open Matrix WeightedMoments
open scoped BigOperators

variable {G H : Type} [Fintype H] [DecidableEq H]
abbrev Nodes (t : H → ℕ) := Index t 0

omit [Fintype H] [DecidableEq H] in
theorem evaluation_permute (t : H → ℕ)
    (x : Nodes t → ℂ) (β : Nodes t → H → ℂ)
    (σ : Equiv.Perm (Nodes t)) :
    evaluation t 0 (x ∘ σ) (β ∘ σ) =
      (evaluation t 0 x β).submatrix σ id := by
  rfl

/-- Reorder actual rows of E and the corresponding columns of its
left inverse. The same identity V E = 1 is preserved. -/
theorem inverse_permute (t : H → ℕ)
    (x : Nodes t → ℂ) (β : Nodes t → H → ℂ)
    (V : Matrix (Nodes t) (Nodes t) ℂ)
    (hV : V * evaluation t 0 x β = 1)
    (σ : Equiv.Perm (Nodes t)) :
    V.submatrix id σ * evaluation t 0 (x ∘ σ) (β ∘ σ) = 1 := by
  classical
  ext i j
  rw [evaluation_permute]
  change (∑ n : Nodes t, V i (σ n) * evaluation t 0 x β (σ n) j) = _
  rw [Equiv.sum_comp σ (fun n => V i n * evaluation t 0 x β n j)]
  exact congrFun (congrFun hV i) j

omit [DecidableEq H] in
/-- The diagonal arrays are transported by precisely the same
permutation, with the original residual matrix held fixed. -/
theorem diagonal_permute (s : G → ℕ) (t : H → ℕ)
    (x : Nodes t → ℂ) (B : Matrix (Output t) (Nodes t) ℂ)
    (A : Matrix (Input s) (Output t) ℂ)
    (σ : Equiv.Perm (Nodes t)) :
    DiagonalEvaluation.diagonalArray s t (x ∘ σ) (B.submatrix id σ) A =
      (DiagonalEvaluation.diagonalArray s t x B A).submatrix id σ := by
  rfl

omit [Fintype H] [DecidableEq H] in
theorem projection_permute (t : H → ℕ)
    (V : Matrix (Nodes t) (Nodes t) ℂ) (σ : Equiv.Perm (Nodes t)) :
    projection t 0 (V.submatrix id σ) = (projection t 0 V).submatrix id σ := by
  rfl

omit [DecidableEq H] in
theorem actual_diagonal_permute (s : G → ℕ) (t : H → ℕ)
    (x : Nodes t → ℂ) (V : Matrix (Nodes t) (Nodes t) ℂ)
    (A : Matrix (Input s) (Output t) ℂ) (σ : Equiv.Perm (Nodes t)) :
    DiagonalEvaluation.diagonalArray s t (x ∘ σ)
        (projection t 0 (V.submatrix id σ)) A =
      (DiagonalEvaluation.diagonalArray s t x (projection t 0 V) A).submatrix id σ := by
  rw [projection_permute,diagonal_permute]

section Support

variable {I E W : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W]

/-- No change of basis on the residual kernel is needed. The subspace
defined by vanishing outside S for the permuted column maps is
exactly the subspace defined by vanishing outside σ(S). -/
theorem supported_permute (C : I → E →ₗ[ℂ] W)
    (σ : Equiv.Perm I) (S : Finset I) :
    SupportDimension.supported (C ∘ σ) S =
      SupportDimension.supported C (S.map σ.toEmbedding) := by
  classical
  ext v
  change (∀ i, i ∉ S → C (σ i) v=0) ↔
    (∀ j, j ∉ S.map σ.toEmbedding → C j v=0)
  constructor
  · intro h j hj
    have hi : σ.symm j ∉ S := by
      intro hm
      exact hj (Finset.mem_map.mpr ⟨σ.symm j,hm,σ.apply_symm_apply j⟩)
    simpa only [σ.apply_symm_apply] using h (σ.symm j) hi
  · intro h i hi
    apply h (σ i)
    intro hm
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hm
    have hj' : j=i := σ.injective he
    exact hi (hj' ▸ hj)

theorem support_finrank_permute (C : I → E →ₗ[ℂ] W)
    (σ : Equiv.Perm I) (S : Finset I) :
    Module.finrank ℂ (SupportDimension.supported (C ∘ σ) S) =
      Module.finrank ℂ (SupportDimension.supported C (S.map σ.toEmbedding)) := by
  rw [supported_permute]

end Support

#print axioms evaluation_permute
#print axioms inverse_permute
#print axioms diagonal_permute
#print axioms projection_permute
#print axioms actual_diagonal_permute
#print axioms supported_permute
#print axioms support_finrank_permute
end ResearchVerification.Friedland.RectH2.RightChartPermutation
