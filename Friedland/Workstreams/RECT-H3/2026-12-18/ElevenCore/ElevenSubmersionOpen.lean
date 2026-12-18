import ElevenStrictSlice

namespace RectangularH3.ElevenCore

open Filter Set

theorem submersion_range_nhds
    {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]
    (f : U → W) (x : U) (D : U →L[ℂ] W)
    (hf : HasStrictFDerivAt f D x) (hD : Function.Surjective D) :
    Set.range f ∈ 𝓝 (f x) := by
  obtain ⟨R,hR⟩ := affine_slice_strict_derivative f x D hf hD
  let g : W → W := fun w => f (x + R w)
  let e : W ≃L[ℂ] W := ContinuousLinearEquiv.refl ℂ W
  have hg : HasStrictFDerivAt g e.toContinuousLinearMap 0 := hR
  have hopen : Set.range g ∈ 𝓝 (g 0) := by
    exact Filter.mem_of_superset (hg.toOpenPartialHomeomorph.target_mem_nhds (by simp))
      (by
        intro y hy
        exact ⟨hg.toOpenPartialHomeomorph.symm y,
          hg.toOpenPartialHomeomorph.right_inv hy⟩)
  apply Filter.mem_of_superset (show Set.range g ∈ 𝓝 (f x) by simpa [g] using hopen)
  rintro y ⟨w,rfl⟩
  exact ⟨x + R w,rfl⟩

theorem strict_joint_fiber_realization
    {U A B : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U → A) (g : U → B) (x : U)
    (D : U →L[ℂ] A × B)
    (hf : f x = 0)
    (hd : HasStrictFDerivAt (fun y => (f y,g y)) D x)
    (hs : Function.Surjective D) :
    {b : B | ∃ y : U, f y = 0 ∧ g y = b} ∈ 𝓝 (g x) := by
  exact fiber_chart_neighborhood f g x hf
    (submersion_range_nhds _ x D hd hs)

#print axioms strict_joint_fiber_realization
end RectangularH3.ElevenCore
