import ElevenMarkedBasisChange

namespace RectangularH3.ElevenCore

variable {W W' D D' V J : Type*}
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup D'] [Module ℂ D']
  [AddCommGroup V] [Module ℂ V]

theorem normalized_scalar_kernel
    (e : W ≃ₗ[ℂ] W') (F : W →ₗ[ℂ] V)
    (v : J → W)
    (hspan : Submodule.span ℂ (Set.range v) = F.ker) :
    Submodule.span ℂ (Set.range (fun j => e (v j))) =
      (F.comp e.symm.toLinearMap).ker := by
  rw [← Set.range_comp, ← Submodule.map_span, hspan]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨e.symm x, hx, e.apply_symm_apply x⟩

theorem normalized_scalar_transverse
    (e : D ≃ₗ[ℂ] D') (T : D →ₗ[ℂ] V)
    (h : Function.Surjective T) :
    Function.Surjective (T.comp e.symm.toLinearMap) :=
  h.comp e.symm.surjective

theorem normalized_scalar_basis
    (e : W ≃ₗ[ℂ] W') (F : W →ₗ[ℂ] V)
    (v : J → W) (hi : LinearIndependent ℂ v)
    (hs : Submodule.span ℂ (Set.range v) = F.ker) :
    LinearIndependent ℂ (fun j => e (v j)) ∧
      Submodule.span ℂ (Set.range (fun j => e (v j))) =
        (F.comp e.symm.toLinearMap).ker := by
  exact ⟨hi.map' e.toLinearMap e.ker,
    normalized_scalar_kernel e F v hs⟩

#print axioms normalized_scalar_basis
end RectangularH3.ElevenCore
