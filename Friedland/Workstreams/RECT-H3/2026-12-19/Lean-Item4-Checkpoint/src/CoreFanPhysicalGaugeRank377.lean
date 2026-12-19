import CoreFanPhysicalTestKernel375
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact rank attained by common quotient-gauge directions, even if the
projected selected crosses have relations. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {K D V W : Type*} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem physical_test_gauge_exact_rank377
    [FiniteDimensional K V] [FiniteDimensional K W]
    (F : D →ₗ[K] V) (P : V →ₗ[K] W) (hP : Function.Surjective P) :
    finrank K (range (physicalTestGauge375 F P)) =
      finrank K (range F) * finrank K W := by
  let pull : ((range F) →ₗ[K] W) →ₗ[K] (D →ₗ[K] W) :=
    { toFun := fun A => A.comp F.rangeRestrict
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective pull := by
    intro A B hab
    ext x
    obtain ⟨a,ha⟩ := x.property
    have hxa : F.rangeRestrict a = x := Subtype.ext ha
    have hh := LinearMap.congr_fun hab a
    change A (F.rangeRestrict a) = B (F.rangeRestrict a) at hh
    rwa [hxa] at hh
  have he : range (physicalTestGauge375 F P) = range pull := by
    ext y
    constructor
    · rintro ⟨A,rfl⟩
      refine ⟨P.comp ((A.comp (range F).subtype)),?_⟩
      rfl
    · rintro ⟨B,rfl⟩
      obtain ⟨L,hL⟩ := B.exists_extend
      obtain ⟨s,hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
      refine ⟨s.comp L,?_⟩
      ext x
      change P (s (L (F x))) = B (F.rangeRestrict x)
      rw [show P (s (L (F x))) = L (F x) from LinearMap.congr_fun hs _]
      exact LinearMap.congr_fun hL (F.rangeRestrict x)
  rw [he,LinearMap.finrank_range_of_inj hi,Module.finrank_linearMap]

#print axioms physical_test_gauge_exact_rank377
end
end RectangularH3.FortyEight.SmallWide
