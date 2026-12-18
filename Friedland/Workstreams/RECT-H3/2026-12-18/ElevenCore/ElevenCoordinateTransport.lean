import ElevenAllChartBases

namespace RectangularH3.ElevenCore

theorem surjective_coordinate_transport
    {U V Uc Vc : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Uc] [Module ℂ Uc] [AddCommGroup Vc] [Module ℂ Vc]
    (D : U →ₗ[ℂ] V) (hD : Function.Surjective D)
    (e : U ≃ₗ[ℂ] Uc) (f : V ≃ₗ[ℂ] Vc) :
    Function.Surjective
      (f.toLinearMap.comp (D.comp e.symm.toLinearMap)) := by
  intro v
  obtain ⟨u,hu⟩ := hD (f.symm v)
  refine ⟨e u, ?_⟩
  simp [LinearMap.comp_apply, hu]

theorem joint_coordinate_transport
    {U A B Uc Ac Bc : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup Uc] [Module ℂ Uc]
    [AddCommGroup Ac] [Module ℂ Ac] [AddCommGroup Bc] [Module ℂ Bc]
    (D : U →ₗ[ℂ] A) (M : U →ₗ[ℂ] B)
    (h : Function.Surjective (D.prod M))
    (e : U ≃ₗ[ℂ] Uc) (a : A ≃ₗ[ℂ] Ac) (b : B ≃ₗ[ℂ] Bc) :
    Function.Surjective
      ((a.toLinearMap.comp (D.comp e.symm.toLinearMap)).prod
        (b.toLinearMap.comp (M.comp e.symm.toLinearMap))) := by
  intro v
  obtain ⟨u,hu⟩ := h (a.symm v.1,b.symm v.2)
  refine ⟨e u, ?_⟩
  have h1 : D u = a.symm v.1 := congrArg Prod.fst hu
  have h2 : M u = b.symm v.2 := congrArg Prod.snd hu
  apply Prod.ext
  · simp [LinearMap.comp_apply, h1]
  · simp [LinearMap.comp_apply, h2]

/-- Coordinates on any finite-dimensional complex vector space. -/
noncomputable def finiteCoordinates (V : Type*) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] :
    V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
  (FiniteDimensional.finBasis ℂ V).equivFun

#print axioms joint_coordinate_transport
end RectangularH3.ElevenCore
