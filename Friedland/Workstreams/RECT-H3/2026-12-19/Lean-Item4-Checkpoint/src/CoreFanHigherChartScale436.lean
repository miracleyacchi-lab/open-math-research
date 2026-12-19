import CoreFanHigherIntrinsicFrame431

namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section
variable {Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [DecidableEq Q] in
theorem higherChart_scale436 (R : Matrix Q Q ℂ) (P : Matrix I Q ℂ) (M : Matrix Q I ℂ)
    (t : ℂ) (ht : t≠0) :
    higherChartRead359 R P (t • M) = higherChartRead359 R P M ∧
      ((P*(t • M)).det≠0 ↔ (P*M).det≠0) := by
  let S : Matrix I I ℂ := t • 1
  have hS : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    change (t • (1 : Matrix I I ℂ)).det≠0
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ ht
  have hMs : M*S=t • M := by
    change M*(t • (1 : Matrix I I ℂ))=t • M
    rw [Matrix.mul_smul,Matrix.mul_one]
  refine ⟨?_,?_⟩
  · rw [←hMs]
    exact higherChartRight359 R P M S hS
  · rw [Matrix.mul_smul,Matrix.det_smul,mul_ne_zero_iff]
    exact ⟨fun h => h.2,fun h => ⟨pow_ne_zero _ ht,h⟩⟩

#print axioms higherChart_scale436
end
end RectangularH3.FortyEight.SmallWide
