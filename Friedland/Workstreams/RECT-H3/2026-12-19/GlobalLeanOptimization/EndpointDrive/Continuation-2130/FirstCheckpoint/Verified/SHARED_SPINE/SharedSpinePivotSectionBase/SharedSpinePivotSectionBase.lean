import SharedSpinePivotSection
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace RectangularH3.SharedSpine
open Matrix

/-- At a fixed invertible pivot B, the polynomial section can be made to
read back any prescribed actual kernel point (x₀,z₀) of the top system.
The chosen free parameter is z₀ / det B. -/
theorem pivot_section_reads_base {K p q : Type*} [Field K] [Fintype p]
    [DecidableEq p] [Fintype q]
    (B : Matrix p p K) (C : Matrix p q K) (hB : B.det ≠ 0)
    (x₀ : p → K) (z₀ : q → K) (hbase : B *ᵥ x₀ + C *ᵥ z₀ = 0) :
    let y := B.det⁻¹ • z₀
    (-(B.adjugate *ᵥ (C *ᵥ y)) = x₀) ∧ B.det • y = z₀ := by
  dsimp only
  let y : q → K := B.det⁻¹ • z₀
  change -(B.adjugate *ᵥ (C *ᵥ y)) = x₀ ∧ B.det • y = z₀
  have hz : B.det • y = z₀ := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ hB,one_smul]
  have hcz : B.det • (C *ᵥ y) = C *ᵥ z₀ := by rw [← Matrix.mulVec_smul, hz]
  have hx : B *ᵥ (-(B.adjugate *ᵥ (C *ᵥ y))) + C *ᵥ (B.det • y) = 0 := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, hcz, hz, neg_add_cancel]
  rw [hz] at hx
  exact ⟨Matrix.mulVec_injective_of_det_ne_zero hB (add_right_cancel (hx.trans hbase.symm)),hz⟩

#print axioms pivot_section_reads_base
end RectangularH3.SharedSpine
