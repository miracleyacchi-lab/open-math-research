import ElevenPerturbedScalarBasis
import ElevenScalarPersistence

namespace RectangularH3.ElevenCore
open Filter Set

theorem scalar_local_basis
    {U P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [CompleteSpace P]
    (f : U × P → (Fin 35 → Fin 13 → ℂ))
    (x : U)
    (D : U →L[ℂ] (Fin 35 → Fin 13 → ℂ))
    (E : P →L[ℂ] (Fin 35 → Fin 13 → ℂ))
    (hf : f (x,0) = 0)
    (hd : HasStrictFDerivAt f
      (D.comp (ContinuousLinearMap.fst ℂ U P) +
       E.comp (ContinuousLinearMap.snd ℂ U P)) (x,0))
    (hs : Function.Surjective D)
    (F : P → ScalarSystem)
    (v : U → Fin 41 → ScalarDomain)
    (W : Set (U × P)) (hw : W ∈ 𝓝 (x,0))
    (hr : ∀ u p, (u,p) ∈ W → Function.Surjective (F p))
    (hi : ∀ u p, (u,p) ∈ W → LinearIndependent ℂ (v u))
    (hk : ∀ u p, f (u,p) = 0 → ∀ j, F p (v u j) = 0)
    (hp : ∀ u j, ∃ a b, v u j = scalarProduct a b) :
    {p : P | ∃ u : U, LinearIndependent ℂ (v u) ∧
      (∀ j, ∃ a b, v u j = scalarProduct a b) ∧
      Submodule.span ℂ (Set.range (v u)) = (F p).ker} ∈ 𝓝 (0 : P) := by
  apply Filter.mem_of_superset
    (restricted_parameterized_fiber f x D E hf hd hs W hw)
  rintro p ⟨u,hu,hzero⟩
  exact ⟨u,hi u p hu,hp u,
    perturbed_scalar_kernel_basis (F p) (hr u p hu) (v u)
      (hi u p hu) (hk u p hzero)⟩

end RectangularH3.ElevenCore
