import ElevenFactorInverse
import ElevenRestrictedSubmersion

namespace RectangularH3.ElevenCore
open Filter Set

/-- The local persistence step of SECOND §3.1. Parameters are taken
in the linear space of systems killing the six fixed marks; only
the other 35 products are varied. The open condition retains the
nonzero basis minor. -/
theorem scalar_basis_persistence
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
    (minor : U × P → ℂ)
    (hm : ContinuousAt minor (x,0))
    (hn : minor (x,0) ≠ 0) :
    {p : P | ∃ u : U, minor (u,p) ≠ 0 ∧ f (u,p) = 0} ∈ 𝓝 (0 : P) := by
  have ho : {q : U × P | minor q ≠ 0} ∈ 𝓝 (x,0) := by
    apply hm.preimage_mem_nhds
    exact isOpen_compl_singleton.mem_nhds hn
  exact restricted_parameterized_fiber f x D E hf hd hs _ ho

end RectangularH3.ElevenCore
