import ElevenIncidenceBasis

namespace RectangularH3.ElevenCore

/-- In matrix coordinates the graph chart is N P⁻¹. At the base
configuration N=0, P=1, so the derivative of the inverse factor drops out. -/
theorem chart_entry_strict
    {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [DecidableEq J]
    (N Q : J → U → ℂ) (DN DQ : J → U →L[ℂ] ℂ)
    (x : U) (k : J)
    (hn : ∀ j, N j x = 0)
    (hq : ∀ j, Q j x = if j = k then 1 else 0)
    (hdn : ∀ j, HasStrictFDerivAt (N j) (DN j) x)
    (hdq : ∀ j, HasStrictFDerivAt (Q j) (DQ j) x) :
    HasStrictFDerivAt (fun y => ∑ j, N j y * Q j y) (DN k) x := by
  classical
  have h := strict_sum_products N Q DN DQ x hdn hdq
  simpa [hn, hq, ite_smul, Finset.sum_ite_eq'] using h

theorem chart_matrix_strict
    {U J L : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [DecidableEq J] [Fintype L]
    (N : L → J → U → ℂ) (Q : J → J → U → ℂ)
    (DN : L → J → U →L[ℂ] ℂ) (DQ : J → J → U →L[ℂ] ℂ)
    (x : U)
    (hn : ∀ l j, N l j x = 0)
    (hq : ∀ j k, Q j k x = if j = k then 1 else 0)
    (hdn : ∀ l j, HasStrictFDerivAt (N l j) (DN l j) x)
    (hdq : ∀ j k, HasStrictFDerivAt (Q j k) (DQ j k) x) :
    HasStrictFDerivAt (fun y (p : L × J) => ∑ j, N p.1 j y * Q j p.2 y)
      (ContinuousLinearMap.pi (fun p : L × J => DN p.1 p.2)) x := by
  apply hasStrictFDerivAt_pi.mpr
  intro p
  exact chart_entry_strict (N p.1) (fun j => Q j p.2)
    (DN p.1) (fun j => DQ j p.2) x p.2
    (hn p.1) (fun j => hq j p.2) (hdn p.1) (fun j => hdq j p.2)

#print axioms chart_matrix_strict

end RectangularH3.ElevenCore
