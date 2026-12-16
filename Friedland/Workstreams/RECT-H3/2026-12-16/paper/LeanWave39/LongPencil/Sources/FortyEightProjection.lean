import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators

/-! Finite complex orthogonal projections without an analytic norm API.
The matrix is constructed for each subcode, even a zero subcode. -/
namespace RectangularH3.FortyEight
open Matrix Module
open scoped Matrix
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem vec_zero_of_sq_zero (v : I → ℂ) (h : star v ⬝ᵥ v = 0) : v = 0 := by
  have hh : ∑ i, Complex.normSq (v i) = 0 := by
    have he := congrArg Complex.re h
    unfold dotProduct at he
    rw [Complex.re_sum, Complex.zero_re] at he
    exact (Finset.sum_congr rfl (fun i _ => (re_star_mul_self (v i)).symm)).trans he
  funext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (v j))).mp hh i (Finset.mem_univ i))

theorem gram_unit [DecidableEq J] (A : Matrix I J ℂ) (h : LinearIndependent ℂ A.col) :
    IsUnit (Aᴴ * A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v he
  apply (Matrix.mulVec_injective_iff.mpr h)
  have e : (Aᴴ * A) *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
  have z : A *ᵥ (u-v) = 0 := by
    apply vec_zero_of_sq_zero
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, e, dotProduct_zero]
  rw [Matrix.mulVec_sub, sub_eq_zero] at z
  exact z

/-- A Hermitian idempotent of trace dim W with every column in W.
In particular the matrix vanishes off the support in its row index. -/
theorem subcode_projection (W : Submodule ℂ (I → ℂ)) :
    ∃ Q : Matrix I I ℂ, Qᴴ = Q ∧ Q * Q = Q ∧
      Q.trace = finrank ℂ W ∧ ∀ i, Q.col i ∈ W := by
  classical
  let J := Fin (finrank ℂ W)
  let v := Module.finBasis ℂ W
  let A : Matrix I J ℂ := Matrix.of fun i j => (v j).val i
  have hi : LinearIndependent ℂ A.col := v.linearIndependent.map' W.subtype W.ker_subtype
  let G := Aᴴ * A
  let Q := A * G⁻¹ * Aᴴ
  have hu : IsUnit G.det := gram_unit A hi
  have he : Q * A = A := by
    unfold Q
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    change A * (G⁻¹ * G) = A
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · have hg : Gᴴ = G := by simp [G]
    unfold Q
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, hg,
      Matrix.mul_assoc]
  · calc Q * Q = Q * (A * G⁻¹ * Aᴴ) := rfl
         _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
  · unfold Q
    rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hu, Matrix.trace_one,
      Fintype.card_fin]
  · intro i
    have hspan : Submodule.span ℂ (Set.range A.col) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (v j).property
    apply hspan
    rw [← Matrix.range_mulVecLin]
    refine ⟨(G⁻¹ * Aᴴ).col i, ?_⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mulVec_single_one]

#print axioms vec_zero_of_sq_zero
#print axioms gram_unit
#print axioms subcode_projection
end
end RectangularH3.FortyEight
