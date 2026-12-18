import ElevenAffineMarkedChart

namespace RectangularH3.ElevenCore

/-- A parameter-dependent equation can be solved for every parameter
near zero if the derivative in the original variables is surjective.
The parameter derivative may be arbitrary. -/
theorem parameterized_fiber_neighborhood
    {U A B : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U × B → A) (x : U)
    (D : U →L[ℂ] A) (E : B →L[ℂ] A)
    (hf : f (x,0) = 0)
    (hd : HasStrictFDerivAt f
      (D.comp (ContinuousLinearMap.fst ℂ U B) +
       E.comp (ContinuousLinearMap.snd ℂ U B)) (x,0))
    (hs : Function.Surjective D) :
    {b : B | ∃ u : U, f (u,b) = 0} ∈ 𝓝 (0 : B) := by
  let P := ContinuousLinearMap.snd ℂ U B
  let J := (D.comp (ContinuousLinearMap.fst ℂ U B) + E.comp P).prod P
  have hj : Function.Surjective J := by
    intro z
    obtain ⟨u,hu⟩ := hs (z.1 - E z.2)
    refine ⟨(u,z.2),?_⟩
    apply Prod.ext
    · change D u + E z.2 = z.1
      rw [hu]
      abel
    · rfl
  have hh := strict_joint_fiber_realization f (fun p : U × B => p.2)
    (x,0) J hf (hd.prodMk P.hasStrictFDerivAt) hj
  apply Filter.mem_of_superset hh
  rintro b ⟨⟨u,v⟩,hu,hv⟩
  change v = b at hv
  exact ⟨u,hv ▸ hu⟩

#print axioms parameterized_fiber_neighborhood

end RectangularH3.ElevenCore
