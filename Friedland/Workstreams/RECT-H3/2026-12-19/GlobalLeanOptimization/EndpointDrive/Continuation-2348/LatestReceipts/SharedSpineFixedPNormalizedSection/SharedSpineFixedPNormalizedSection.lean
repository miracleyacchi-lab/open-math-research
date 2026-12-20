import SharedSpineFixedPSection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.SharedSpine
open Matrix
variable {K V I D : Type*} [Field K] [Fintype V] [Fintype I] [Fintype D]
    [DecidableEq I] [DecidableEq V]

/-- The chart insert can be chosen so its denominator is exactly 1 at the
actual jointly direct reference, rather than merely nonzero. -/
theorem fixedP_pivot_normalized (Z₀ : Matrix I V K)
    (hZ : Function.Injective Z₀ᵀ.mulVec) :
    ∃ E : Matrix V I K, Z₀ * E = 1 := by
  classical
  obtain ⟨L,hL⟩ := Z₀ᵀ.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (by simpa only [Matrix.toLin'_apply', Matrix.coe_mulVecLin] using hZ))
  have h : L.toMatrix' * Z₀ᵀ = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hL
  exact ⟨L.toMatrix'ᵀ, by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one] using congrArg Matrix.transpose h⟩

omit [DecidableEq V] in
/-- Centered prescription on the same P; the raw polynomial numerator is
converted into the actual A by dividing by its one pivot determinant. -/
theorem fixedP_prescription_divide
    (Z : Matrix I V K) (Θ : Matrix I D K) (P : Matrix D V K)
    (L : Matrix I I K) (B : Matrix V V K) (E : Matrix V I K)
    (hΔ : (Z*E).det ≠ 0) :
    Z * ((Z*E).det⁻¹ • fixedPSectionNumerator Z Θ P L B E) + Θ * P = L * Z := by
  have h := congrArg (fun M : Matrix I V K => (Z*E).det⁻¹ • M)
    (fixedP_prescription_on_original_rows Z Θ P L B E)
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hΔ, one_smul] at h
  simpa only [Matrix.mul_smul] using h

#print axioms fixedP_pivot_normalized
#print axioms fixedP_prescription_divide
end RectangularH3.SharedSpine
