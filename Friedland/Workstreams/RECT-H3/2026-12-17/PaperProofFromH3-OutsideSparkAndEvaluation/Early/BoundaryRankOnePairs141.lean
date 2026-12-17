import Boundary3DQuotient141
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! Genuine transversality witnesses for arbitrary numbers of scalar
rank-one pair tests on the dimension-sized quotient axes. A distinct
coordinate tensor is selected for every pair; surjectivity is proved
without comparing numerical observed ranks. -/
namespace RectangularH3.OddBoundary141

open Module Submodule
open scoped BigOperators

private noncomputable def coeffForm {m n : ℕ} (coef : Fin m × Fin n → ℂ) :
    Forms3 (Fin m→ℂ) (Fin n→ℂ) :=
  ∑ j : Fin m × Fin n, coef j •
    (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.proj j.1) (LinearMap.proj j.2)

private def axis {n : ℕ} (i : Fin n) : Fin n→ℂ := fun j => if j=i then 1 else 0

private theorem coeffForm_axis {m n : ℕ} (coef : Fin m × Fin n→ℂ)
    (i : Fin m) (j : Fin n) : coeffForm coef (axis i) (axis j)=coef (i,j) := by
  unfold coeffForm
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.compl₁₂_apply,
    LinearMap.proj_apply,LinearMap.mul_apply',smul_eq_mul]
  rw [Finset.sum_eq_single (i,j)]
  · simp [axis]
  · intro k _ hk
    have h : k.1≠i ∨ k.2≠j := by
      by_contra! he
      exact hk (Prod.ext he.1 he.2)
    rcases h with h|h <;> simp [axis,h]
  · simp

/-- Stronger than a rank inequality: the output values of the prescribed
pair tests are arbitrary with these explicit coordinate pairs. -/
theorem coordinate_pair_eval_surjective {m n p : ℕ} (h : p≤m*n) :
    ∃ x : Fin p→(Fin m→ℂ), ∃ y : Fin p→(Fin n→ℂ), Function.Surjective (pairEval x y) := by
  let e : Fin p ↪ Fin m × Fin n := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  let x (i : Fin p) := axis (e i).1
  let y (i : Fin p) := axis (e i).2
  refine ⟨x,y,?_⟩
  intro b
  let b' := Function.extend e b 0
  refine ⟨coeffForm b',?_⟩
  funext i
  exact (coeffForm_axis _ _ _).trans (e.injective.extend_apply b 0 i)

/-- The exact remaining dimension is attained in these coordinate
models. This is a local witness; common variation of several derived
quotients still needs the simultaneous generic bridge. -/
theorem coordinate_pair_residual_dim {m n p : ℕ} (h : p≤m*n) :
    ∃ x : Fin p→(Fin m→ℂ), ∃ y : Fin p→(Fin n→ℂ),
      Function.Surjective (pairEval x y) ∧ finrank ℂ (pairEval x y).ker=m*n-p := by
  obtain ⟨x,y,hxy⟩ := coordinate_pair_eval_surjective h
  exact ⟨x,y,hxy,by simpa using residual_finrank_of_surj x y hxy⟩

#print axioms coordinate_pair_eval_surjective
#print axioms coordinate_pair_residual_dim
end RectangularH3.OddBoundary141
