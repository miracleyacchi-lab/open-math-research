import ElevenActualMarkedCoordinates

namespace RectangularH3.ElevenCore

/-- Coordinate realization bridge: the derivative identity is explicit,
so the analytic theorem cannot silently substitute a different map. -/
theorem actual_local_bridge
    {U A B Uc Ac Bc : Type*}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup Uc] [NormedSpace ℂ Uc]
    [NormedAddCommGroup Ac] [NormedSpace ℂ Ac]
    [NormedAddCommGroup Bc] [NormedSpace ℂ Bc]
    [FiniteDimensional ℂ Ac] [FiniteDimensional ℂ Bc]
    [CompleteSpace Ac] [CompleteSpace Bc]
    (D : U →ₗ[ℂ] A) (M : U →ₗ[ℂ] B)
    (hs : Function.Surjective (D.prod M))
    (e : U ≃ₗ[ℂ] Uc) (a : A ≃ₗ[ℂ] Ac) (b : B ≃ₗ[ℂ] Bc)
    (f : Uc → Ac) (g : Uc → Bc) (x : Uc)
    (J : Uc →L[ℂ] Ac × Bc)
    (hf : f x = 0)
    (hd : HasStrictFDerivAt (fun y => (f y,g y)) J x)
    (hJ : ∀ u, J (e u) = (a (D u),b (M u))) :
    {z : Bc | ∃ y : Uc, f y = 0 ∧ g y = z} ∈ 𝓝 (g x) := by
  apply strict_joint_fiber_realization f g x J hf hd
  intro z
  obtain ⟨u,hu⟩ := hs (a.symm z.1,b.symm z.2)
  refine ⟨e u, ?_⟩
  rw [hJ]
  have h1 : D u = a.symm z.1 := congrArg Prod.fst hu
  have h2 : M u = b.symm z.2 := congrArg Prod.snd hu
  apply Prod.ext
  · simp [h1]
  · simp [h2]

#print axioms actual_local_bridge

end RectangularH3.ElevenCore
