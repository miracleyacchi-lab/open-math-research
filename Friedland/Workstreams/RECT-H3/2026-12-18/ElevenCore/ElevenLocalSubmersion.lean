import ElevenLocalDominance

namespace RectangularH3.ElevenCore

/-- A surjective linear map admits a linear right inverse. -/
theorem linear_section_of_surjective
    {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (D : U →ₗ[ℂ] W) (hD : Function.Surjective D) :
    ∃ R : W →ₗ[ℂ] U, D.comp R = LinearMap.id := by
  classical
  let b := Basis.ofVectorSpace ℂ W
  choose v hv using fun i => hD (b i)
  refine ⟨b.constr ℂ v, ?_⟩
  apply b.ext
  intro i
  simp [hv]

/-- Restrict a submersion to an affine slice on which the derivative
is the identity. This uses finite dimensionality only for continuity
of the chosen linear section. -/
theorem affine_slice_derivative
    {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W]
    (f : U → W) (x : U) (D : U →L[ℂ] W)
    (hf : HasFDerivAt f D x) (hD : Function.Surjective D) :
    ∃ R : W →L[ℂ] U,
      HasFDerivAt (fun w : W => f (x + R w))
        (ContinuousLinearMap.id ℂ W) 0 := by
  obtain ⟨R,hR⟩ := linear_section_of_surjective D.toLinearMap hD
  let Rc : W →L[ℂ] U := R.toContinuousLinearMap
  have hs : D.comp Rc = ContinuousLinearMap.id ℂ W := by
    ext w
    exact LinearMap.congr_fun hR w
  refine ⟨Rc, ?_⟩
  have hi : HasFDerivAt (fun w : W => x + Rc w) Rc 0 :=
    Rc.hasFDerivAt.const_add x
  have hh := hf.comp 0 hi
  simpa [hs] using hh

#print axioms linear_section_of_surjective
#print axioms affine_slice_derivative

end RectangularH3.ElevenCore
