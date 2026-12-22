import SharedSpineFullMultibatchPencil
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module

/-- The basis-vector calculation already used in the original directness proof. -/
theorem batchLiteralCovector_sum_coordinate1616
    {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (n : D → ℕ) (lam : K) (g : D) (j : Fin (n g+1)) (c : D → K) :
    (∑ d, c d • batchLiteralCovector n lam d)
      (batchCoreF0 n (Pi.single g (Pi.single j 1))) = c g * lam ^ j.val := by
  classical
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single g]
  · simp [batchLiteralCovector, batchCoreF0, blockF0, Fintype.linearCombination_apply_single]
  · intro g' _ hg'
    simp [batchLiteralCovector, batchCoreF0, blockF0, hg']
  · intro hg
    exact (hg (Finset.mem_univ g)).elim

#print axioms batchLiteralCovector_sum_coordinate1616
end RectangularH3.SharedSpine
