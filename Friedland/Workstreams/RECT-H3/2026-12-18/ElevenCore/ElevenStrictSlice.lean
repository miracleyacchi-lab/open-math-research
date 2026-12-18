import ElevenLocalSubmersion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace RectangularH3.ElevenCore

theorem affine_slice_strict_derivative
    {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W]
    (f : U → W) (x : U) (D : U →L[ℂ] W)
    (hf : HasStrictFDerivAt f D x) (hD : Function.Surjective D) :
    ∃ R : W →L[ℂ] U,
      HasStrictFDerivAt (fun w : W => f (x + R w))
        (ContinuousLinearMap.id ℂ W) 0 := by
  obtain ⟨R,hR⟩ := linear_section_of_surjective D.toLinearMap hD
  let Rc : W →L[ℂ] U := R.toContinuousLinearMap
  have hs : D.comp Rc = ContinuousLinearMap.id ℂ W := by
    ext w
    exact LinearMap.congr_fun hR w
  refine ⟨Rc, ?_⟩
  have hi : HasStrictFDerivAt (fun w : W => x + Rc w) Rc 0 :=
    Rc.hasStrictFDerivAt.const_add x
  have hh := hf.comp 0 hi
  simpa [hs] using hh

#print axioms affine_slice_strict_derivative
end RectangularH3.ElevenCore
