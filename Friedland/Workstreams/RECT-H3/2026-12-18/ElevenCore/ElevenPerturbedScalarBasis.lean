import ElevenScalarMarkedSystem

namespace RectangularH3.ElevenCore

/-- SECOND §3.1: once the open rank conditions and the incidence
equations hold, no explicit computation of a perturbed basis is needed. -/
theorem perturbed_scalar_kernel_basis
    (F : ScalarSystem) (hF : Function.Surjective F)
    (v : Fin 41 → ScalarDomain)
    (hv : LinearIndependent ℂ v)
    (hk : ∀ j, F (v j) = 0) :
    Submodule.span ℂ (Set.range v) = F.ker := by
  have hr : Module.finrank ℂ F.range = 13 := by
    rw [LinearMap.range_eq_top.mpr hF, finrank_top]
    simp [ScalarTarget]
  have hd := LinearMap.finrank_range_add_finrank_ker F
  have hdim : Module.finrank ℂ ScalarDomain = 54 := by
    simp [ScalarDomain]
  have hker : Module.finrank ℂ F.ker = 41 := by omega
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hk j
  · rw [hker, finrank_span_eq_card hv]
    simp

end RectangularH3.ElevenCore
