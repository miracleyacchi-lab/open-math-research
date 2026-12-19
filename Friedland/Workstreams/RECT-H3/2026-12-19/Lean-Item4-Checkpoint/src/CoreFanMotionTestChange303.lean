import CoreFanMotionActualContact301

namespace RectangularH3.Projective.MotionLift
open LinearMap Module
noncomputable section
variable {K U A B W : Type*} [Field K]
 [AddCommGroup U] [Module K U] [AddCommGroup A] [Module K A]
 [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]

private theorem image_iff303 (F : U →ₗ[K] A) (H : U →ₗ[K] Module.Dual K U)
    (X : U →ₗ[K] W) (v : W) :
    v ∈ contactImage132 F H X ↔
      ∃ u : U, X u=v ∧ F u=0 ∧ ∀ w : U, F w=0 → H u w=0 := by
  constructor
  · rintro ⟨⟨u,g⟩,hg,rfl⟩
    exact ⟨u,rfl,(border_radical132 F H u).mp ⟨g,hg⟩⟩
  · rintro ⟨u,rfl,hu⟩
    obtain ⟨g,hg⟩ := (border_radical132 F H u).mpr hu
    exact ⟨⟨u,g⟩,hg,rfl⟩

/-- Using the labelled spanning forms or any coordinate basis of the
same support does not change the exact contact readout, even though the
two bordered systems have different multiplier spaces. -/
theorem contactImage_test_kernel303 (D : U →ₗ[K] A) (E : U →ₗ[K] B)
    (h : LinearMap.ker D=LinearMap.ker E)
    (H : U →ₗ[K] Module.Dual K U) (X : U →ₗ[K] W) :
    contactImage132 D H X=contactImage132 E H X := by
  have ht (u : U) : D u=0 ↔ E u=0 := by
    change u ∈ LinearMap.ker D ↔ u ∈ LinearMap.ker E
    rw [h]
  ext v
  rw [image_iff303 D H X v,image_iff303 E H X v]
  simp only [ht]

#print axioms contactImage_test_kernel303
end
end RectangularH3.Projective.MotionLift
