import ElevenScalarEvaluation
import Mathlib.LinearAlgebra.Vandermonde

namespace RectangularH3.ElevenCore

open scoped BigOperators

theorem scalarEvaluation_surjective
    (nodes : Fin 13 → ℂ) (hn : Function.Injective nodes) :
    Function.Surjective (scalarEvaluation nodes) := by
  classical
  let A : Matrix (Fin 13) (Fin 13) ℂ := Matrix.vandermonde nodes
  have hd : A.det ≠ 0 := by
    rw [show A = Matrix.vandermonde nodes from rfl, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro he
    have hij := hn he
    subst j
    simpa using hj
  letI : Invertible A.det := invertibleOfNonzero hd
  apply scalarEvaluation_surjective_of_vandermonde
  intro v
  refine ⟨A⁻¹.mulVec v, ?_⟩
  have he : A.mulVec (A⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv, Matrix.one_mulVec]
  funext j
  simpa [A, Matrix.vandermonde, Matrix.mulVec, dotProduct, mul_comm] using congrFun he j

theorem scalarEvaluation_kernel_dimension
    (nodes : Fin 13 → ℂ) (hn : Function.Injective nodes) :
    Module.finrank ℂ (scalarEvaluation nodes).ker = 41 := by
  have hs := scalarEvaluation_surjective nodes hn
  have hr : Module.finrank ℂ (scalarEvaluation nodes).range = 13 := by
    rw [LinearMap.range_eq_top.mpr hs, finrank_top]
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (scalarEvaluation nodes)
  rw [hr] at h
  have hdim : Module.finrank ℂ (Fin 9 × Fin 6 → ℂ) = 54 := by simp
  omega

#print axioms scalarEvaluation_kernel_dimension
end RectangularH3.ElevenCore
