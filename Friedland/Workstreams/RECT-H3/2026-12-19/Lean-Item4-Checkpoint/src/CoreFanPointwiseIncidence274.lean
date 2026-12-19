import ProjectiveContactRanks110

/-! Standalone extraction of the final pointwise rank comparison from
HigherSameRealizedCharge143. Border-path geometry is a separate input. -/
namespace RectangularH3.Projective
open LinearMap Module
noncomputable section

variable {K U T L Z C W : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup L] [Module K L]
  [AddCommGroup Z] [Module K Z]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  [AddCommGroup W] [Module K W]

/-- Pointwise charged incidence. The record and flag differential is
bounded by the tangent kernel of one incidence. Every true fixed-record
Gale direction contributes vertically to the very same rank account. -/
theorem higher_pointwise_charged_incidence143
    (record : T →ₗ[K] L) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (linearize : C →ₗ[K] W) (hConstraints : Function.Surjective linearize)
    (actual : T →ₗ[K] C) (hActual : linearize.comp actual=0)
    (forget : C →ₗ[K] L × Z) (hForget : forget.comp actual=record.prod flag) :
    finrank K L + finrank K (LinearMap.range (flag.comp gale)) + finrank K W ≤
      finrank K C := by
  have hVert : LinearMap.range (flag.comp gale) ≤ (LinearMap.ker record).map flag := by
    rintro _ ⟨u,rfl⟩
    refine ⟨gale u,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact DFunLike.congr_fun hVertical u
  have hl := rank_projected_kernel record flag
  rw [LinearMap.range_eq_top.mpr hRecord,finrank_top] at hl
  have hz := Submodule.finrank_mono hVert
  have hActualRange : LinearMap.range actual ≤ LinearMap.ker linearize := by
    rintro _ ⟨t,rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hActual t)
  have hIncidence : finrank K (LinearMap.range (record.prod flag)) ≤
      finrank K (LinearMap.ker linearize) := by
    have hsub : LinearMap.range (record.prod flag) ≤
        (LinearMap.ker linearize).map forget := by
      rw [← hForget,LinearMap.range_comp]
      exact Submodule.map_mono hActualRange
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le forget (LinearMap.ker linearize))
  have hC := linearize.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hConstraints,finrank_top] at hC
  omega

#print axioms higher_pointwise_charged_incidence143

end
end RectangularH3.Projective

namespace RectangularH3.Projective
open LinearMap Module
noncomputable section
variable {K U T L Z Z₀ C W : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup L] [Module K L]
  [AddCommGroup Z] [Module K Z] [AddCommGroup Z₀] [Module K Z₀]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  [AddCommGroup W] [Module K W]

/-- Combine the literal same-fibre Gale charge with the differential
of the actual pointwise incidence. The record and Gale directions are
not assumed independent; the Gale directions have zero record
derivative, and the stated chart identification is imposed. -/
theorem higher_pointwise_comparison_of_actual_charge143
    (record : T →ₗ[K] L) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : flag.comp gale=chart.toLinearMap.comp dZ)
    (linearize : C →ₗ[K] W) (hConstraints : Function.Surjective linearize)
    (actual : T →ₗ[K] C) (hActual : linearize.comp actual=0)
    (forget : C →ₗ[K] L × Z) (hForget : forget.comp actual=record.prod flag)
    (rw cp budget overhead fee : ℕ)
    (hCharge : 1+rw≤finrank K (LinearMap.range dZ)+cp)
    (hSpace : finrank K C≤finrank K L+budget+overhead)
    (hCost : overhead+fee≤finrank K W) :
    fee+((1+rw)-cp)≤budget := by
  have H := higher_pointwise_charged_incidence143 record flag gale hVertical hRecord
    linearize hConstraints actual hActual forget hForget
  rw [hChart,LinearMap.range_comp,LinearEquiv.finrank_map_eq] at H
  omega

#print axioms higher_pointwise_comparison_of_actual_charge143

end
end RectangularH3.Projective
