import CoreFanHigherChartMatrix359

/-! Every intrinsic marked graph tuple, with no direct-sum assumption,
has a chart-only raw probe. This supplies the input to the independent
rank-open selection in HIGHER, not a numerical witness. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section
variable {Q V : Type} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]

theorem higherIntrinsicProbe376
    (M₀ : Matrix Q V ℂ) (P : Matrix V Q ℂ) (Y : Matrix Q V ℂ)
    (hP : P*M₀=1) (hY : P*Y=0) :
    (P*(M₀+Y)).det≠0 ∧ higherChartRead359 (1-M₀*P) P (M₀+Y)=Y := by
  have h : P*(M₀+Y)=1 := by rw [Matrix.mul_add,hP,hY,add_zero]
  refine ⟨by rw [h,Matrix.det_one]; exact one_ne_zero,?_⟩
  have hOne : (1 : Matrix V V ℂ)⁻¹=1 := by
    simpa only [Matrix.one_mul] using Matrix.mul_nonsing_inv (1 : Matrix V V ℂ)
      (by rw [Matrix.det_one]; exact isUnit_one)
  rw [higherChartRead359,h,hOne,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,h,Matrix.mul_one]
  exact add_sub_cancel_left M₀ Y

#print axioms higherIntrinsicProbe376
end
end RectangularH3.FortyEight.SmallWide
