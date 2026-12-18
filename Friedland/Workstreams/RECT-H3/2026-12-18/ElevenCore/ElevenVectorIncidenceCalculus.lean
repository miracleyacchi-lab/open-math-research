import ElevenIncidenceCalculus

namespace RectangularH3.ElevenCore

open scoped BigOperators

theorem vector_incidence_strict
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {L J K : Type*} [Fintype L] [Fintype J] [Fintype K]
    (f : L → J → K → U →L[ℂ] ℂ)
    (a : J → U →L[ℂ] ℂ) (b : K → U →L[ℂ] ℂ) (x : U) :
    HasStrictFDerivAt
      (fun y l => ∑ j, ∑ k, f l j k y * a j y * b k y)
      (ContinuousLinearMap.pi (fun l =>
        ∑ j, ∑ k, (f l j k x * a j x) • b k +
          b k x • (f l j k x • a j + a j x • f l j k))) x := by
  apply hasStrictFDerivAt_pi.mpr
  intro l
  exact incidence_linear_coordinates_strict (f l) a b x

theorem vector_incidence_derivative_apply
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {L J K : Type*} [Fintype L] [Fintype J] [Fintype K]
    (f : L → J → K → U →L[ℂ] ℂ)
    (a : J → U →L[ℂ] ℂ) (b : K → U →L[ℂ] ℂ) (x d : U) (l : L) :
    (ContinuousLinearMap.pi (fun l =>
        ∑ j, ∑ k, (f l j k x * a j x) • b k +
          b k x • (f l j k x • a j + a j x • f l j k))) d l =
      ∑ j, ∑ k, (f l j k d * a j x * b k x +
        f l j k x * (a j d * b k x + a j x * b k d)) := by
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms vector_incidence_strict
#print axioms vector_incidence_derivative_apply

end RectangularH3.ElevenCore
