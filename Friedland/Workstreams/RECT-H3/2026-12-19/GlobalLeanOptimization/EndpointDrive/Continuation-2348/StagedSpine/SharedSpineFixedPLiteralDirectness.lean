import SharedSpineFullMultibatchPencil
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module

set_option maxHeartbeats 800000 in
/-- Literal block/Vandermonde proof of the projected directness premise,
using the entire proved pencil annihilator, before changing to the fixed P. -/
theorem batch_literal_projected_annihilators_direct
    {K D : Type} [Field K] [Fintype D] [DecidableEq D] {t : ℕ}
    (n : D → ℕ) (lam : Fin t → K) (hlam : Function.Injective lam)
    (hlen : ∀ g, t ≤ n g+1)
    (φ : Fin t → Dual K (BatchCoreOutput K n))
    (hAnn : ∀ i y, φ i (batchCoreFp n y - lam i • batchCoreF0 n y) = 0)
    (hSum : ∑ i, (φ i).comp (batchCoreF0 n) = 0) :
    φ = 0 := by
  classical
  have hs : ∀ i, φ i ∈ Submodule.span K (Set.range (batchLiteralCovector n (lam i))) :=
    fun i => (batch_first_pencil_annihilator_exact n (lam i) (φ i)).mp (hAnn i)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hs i)
  let M := Matrix.vandermonde lam
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hlam))
  have hzero (g : D) : ∀ i, c i g = 0 := by
    apply Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_rows_of_isUnit hM)
    funext j
    let j' : Fin (n g+1) := Fin.castLE (hlen g) j
    have hz := LinearMap.congr_fun hSum (Pi.single g (Pi.single j' 1))
    have hφ (i : Fin t) :
        φ i (batchCoreF0 n (Pi.single g (Pi.single j' 1))) = c i g * lam i ^ j.val := by
      rw [← hc i]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single g]
      · simp [batchLiteralCovector, batchCoreF0, blockF0, j', Fintype.linearCombination_apply_single]
      · intro g' _ hg'
        simp [batchLiteralCovector, batchCoreF0, blockF0, hg']
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      hφ, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.row, M,
      Matrix.vandermonde_apply] using hz
  funext i
  rw [← hc i]
  simp [hzero]

#print axioms batch_literal_projected_annihilators_direct
end RectangularH3.SharedSpine
