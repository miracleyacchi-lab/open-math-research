import ElevenFlexibleSlotDensity

namespace RectangularH3.ElevenCore

/-- Dense prescriptions pull back along a continuous linear evaluation
with a continuous linear right inverse. The correction preserves the
unprescribed complement. -/
theorem dense_prescription_pullback
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (R : Y →L[ℂ] X)
    (hr : ∀ y, L (R y) = y)
    (S : Set Y) (hd : Dense S) :
    Dense {x : X | L x ∈ S} := by
  intro x
  let g : Y → X := fun y => x + R (y - L x)
  have hg : Continuous g :=
    continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
  have hx : L x ∈ closure S := hd (L x)
  have hm : g (L x) ∈ closure (g '' S) :=
    hg.image_closure_subset_closure_image S ⟨L x, hx, rfl⟩
  have he : g (L x) = x := by simp [g]
  rw [he] at hm
  apply closure_mono _ hm
  rintro _ ⟨y, hy, rfl⟩
  change L (g y) ∈ S
  simpa [g, map_add, hr, add_sub_cancel] using hy

/-- If realizability depends only on the prescribed values, dense
prescriptions imply dense realizable maps. -/
theorem dense_realizations_of_prescriptions
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (R : Y →L[ℂ] X)
    (hr : ∀ y, L (R y) = y)
    (S : Set Y) (hd : Dense S) (T : Set X)
    (hreal : ∀ x, L x ∈ S → x ∈ T) :
    Dense T :=
  (dense_prescription_pullback L R hr S hd).mono hreal

end RectangularH3.ElevenCore
