import ElevenCramerChart

namespace RectangularH3.ElevenCore

theorem joint_chart_realization
    {U J K L C E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [DecidableEq J] [Fintype K] [Fintype L]
    [Fintype C] [Fintype E]
    (f : C → J → K → U →L[ℂ] ℂ)
    (a : J → U →L[ℂ] ℂ) (b : K → U →L[ℂ] ℂ)
    (P : E → U → Matrix J J ℂ)
    (N : E → L → J → U →L[ℂ] ℂ) (x : U)
    (hp : ∀ e, P e x = 1)
    (hP : ∀ e i j, ∃ D : U →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => P e y i j) D x)
    (hn : ∀ e l j, N e l j x = 0)
    (hf : (fun c => ∑ j, ∑ k, f c j k x * a j x * b k x) = 0)
    (hs : Function.Surjective
      ((ContinuousLinearMap.pi (fun c =>
        ∑ j, ∑ k, (f c j k x * a j x) • b k +
          b k x • (f c j k x • a j + a j x • f c j k))).prod
        (ContinuousLinearMap.pi (fun e =>
          ContinuousLinearMap.pi (fun p : L × J => N e p.1 p.2))))) :
    {z : E → L × J → ℂ | ∃ y : U,
      (fun c => ∑ j, ∑ k, f c j k y * a j y * b k y) = 0 ∧
      (fun e (p : L × J) => ∑ j, N e p.1 j y *
        cramerInverse (P e y) j p.2) = z} ∈ 𝓝 (0 : E → L × J → ℂ) := by
  classical
  have hF := vector_incidence_strict f a b x
  have hG : HasStrictFDerivAt
      (fun y e (p : L × J) => ∑ j, N e p.1 j y *
        cramerInverse (P e y) j p.2)
      (ContinuousLinearMap.pi (fun e =>
        ContinuousLinearMap.pi (fun p : L × J => N e p.1 p.2))) x := by
    apply hasStrictFDerivAt_pi.mpr
    intro e
    exact cramer_chart_strict (P e) (fun l j y => N e l j y)
      (N e) x (hp e) (hP e) (hn e)
      (fun l j => (N e l j).hasStrictFDerivAt)
  have hh := strict_joint_fiber_realization _ _ x _ hf (hF.prodMk hG) hs
  simpa [hn] using hh

#print axioms joint_chart_realization

end RectangularH3.ElevenCore
