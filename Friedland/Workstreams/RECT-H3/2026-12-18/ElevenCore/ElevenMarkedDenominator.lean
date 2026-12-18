import ElevenFlatMarkedFrame

namespace RectangularH3.ElevenCore

variable {A V : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup V] [Module ℂ V]

def markedDenominator (P : V →ₗ[ℂ] A) (f G : A →ₗ[ℂ] V) :=
  P.comp (f + G)

theorem markedDenominator_affine
    (P : V →ₗ[ℂ] A) (f G : A →ₗ[ℂ] V)
    (h : P.comp f = LinearMap.id) :
    markedDenominator P f G = LinearMap.id + P.comp G := by
  ext a
  have ha := DFunLike.congr_fun h a
  change P (f a) = a at ha
  simp [markedDenominator, LinearMap.comp_apply, ha]

theorem markedDenominator_base
    (P : V →ₗ[ℂ] A) (f : A →ₗ[ℂ] V)
    (h : P.comp f = LinearMap.id) :
    markedDenominator P f 0 = LinearMap.id := by
  simpa [markedDenominator] using h

theorem six_denominators_neighborhood
    {U J : Type*} [TopologicalSpace U] [Fintype J] [DecidableEq J]
    (P : Fin 6 → U → Matrix J J ℂ) (x : U)
    (hc : ∀ i, ContinuousAt (fun u => (P i u).det) x)
    (hb : ∀ i, P i x = 1) :
    {u : U | ∀ i, (P i u).det ≠ 0} ∈ 𝓝 x := by
  apply finite_minors_neighborhood (fun i u => (P i u).det) x hc
  intro i
  simp [hb i]

theorem marked_frame_injective_of_denominator
    (P : V →ₗ[ℂ] A) (f G : A →ₗ[ℂ] V)
    (h : Function.Injective (markedDenominator P f G)) :
    Function.Injective (f + G) := by
  intro a b hab
  apply h
  exact congrArg P hab

end RectangularH3.ElevenCore
