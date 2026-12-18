import ElevenRestrictedFiber

namespace RectangularH3.ElevenCore

open Filter Set

theorem restricted_submersion_image
    {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]
    (f : U → W) (x : U) (D : U →L[ℂ] W)
    (hf : HasStrictFDerivAt f D x) (hs : Function.Surjective D)
    (S : Set U) (hS : S ∈ 𝓝 x) :
    f '' S ∈ 𝓝 (f x) := by
  obtain ⟨R,hR⟩ := affine_slice_strict_derivative f x D hf hs
  let g : W → W := fun w => f (x + R w)
  let e : W ≃L[ℂ] W := ContinuousLinearEquiv.refl ℂ W
  have hg : HasStrictFDerivAt g e.toContinuousLinearMap 0 := hR
  let H := hg.toOpenPartialHomeomorph
  have hT : H.target ∈ 𝓝 (g 0) := H.target_mem_nhds (by simp [H])
  have hc : ContinuousAt (fun w : W => x + R w) 0 :=
    (continuous_const.add R.continuous).continuousAt
  have hpre : (fun w : W => x + R w) ⁻¹' S ∈ 𝓝 (0 : W) := by
    apply hc.preimage_mem_nhds
    simpa using hS
  have hinv : ContinuousAt H.symm (g 0) := by
    apply H.symm.continuousAt
    exact mem_of_mem_nhds hT
  have hz : H.symm (g 0) = 0 := by
    apply H.left_inv
    exact mem_of_mem_nhds (H.source_mem_nhds (by simp [H]))
  have hpre' : H.symm ⁻¹' ((fun w : W => x + R w) ⁻¹' S) ∈ 𝓝 (g 0) := by
    apply hinv.preimage_mem_nhds
    rwa [hz]
  have hh := inter_mem hT hpre'
  have himage : f '' S ∈ 𝓝 (g 0) := by
    apply Filter.mem_of_superset hh
    intro y hy
    exact ⟨x + R (H.symm y),hy.2,H.right_inv hy.1⟩
  simpa [g] using himage

theorem restricted_parameterized_fiber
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
    (hs : Function.Surjective D)
    (W : Set (U × B)) (hw : W ∈ 𝓝 (x,0)) :
    {b : B | ∃ u : U, (u,b) ∈ W ∧ f (u,b) = 0} ∈ 𝓝 (0 : B) := by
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
  apply restricted_fiber_of_local_image f W
  simpa [hf] using restricted_submersion_image
    (fun p : U × B => (f p,p.2)) (x,0) J
    (hd.prodMk P.hasStrictFDerivAt) hj W hw

#print axioms restricted_parameterized_fiber
end RectangularH3.ElevenCore
