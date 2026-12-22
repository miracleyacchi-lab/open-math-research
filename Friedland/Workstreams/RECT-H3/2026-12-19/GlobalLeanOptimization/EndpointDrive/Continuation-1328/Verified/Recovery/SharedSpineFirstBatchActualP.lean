import SharedSpineFirstBatchPosition

namespace RectangularH3.SharedSpine
open Module LinearMap

/-- The projection passed to all later rows is the actual second component
of the sheared first companion, without selecting a new surjection. -/
theorem firstBatch_changed_sameP
    {K Y D : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D)
    (F : Y →ₗ[K] Y × D) :
    (LinearMap.snd K Y D).comp (firstBatchChangedRow E C F) =
      ((LinearMap.snd K Y D).comp F).comp (firstBatchCoreChange E).toLinearMap := by
  rfl

theorem firstBatch_changed_P_onto
    {K Y D : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D)
    (F : Y →ₗ[K] Y × D) (h : Function.Surjective ((LinearMap.snd K Y D).comp F)) :
    Function.Surjective ((LinearMap.snd K Y D).comp (firstBatchChangedRow E C F)) := by
  rw [firstBatch_changed_sameP]
  exact h.comp (firstBatchCoreChange E).surjective

#print axioms firstBatch_changed_P_onto
end RectangularH3.SharedSpine
