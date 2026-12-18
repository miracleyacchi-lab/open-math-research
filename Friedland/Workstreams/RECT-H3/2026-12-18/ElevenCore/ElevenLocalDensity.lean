import ElevenPolynomialGenericSelection

namespace RectangularH3.ElevenCore

open Filter Set

/-- A locally realized set meets every polynomial nonvanishing condition
whose affine-line restrictions are polynomial. This is the density
conclusion, not a claim of Zariski openness. -/
theorem local_realization_polynomial_test
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (S : Set V) (x : V) (hS : S ∈ 𝓝 x)
    (f : V → ℂ) (w : V) (hw : f w ≠ 0)
    (hl : ∀ v : V, ∃ p : Polynomial ℂ, ∀ t : ℂ,
      p.eval t = f (v + t • (w-v))) :
    ∃ v ∈ S, f v ≠ 0 := by
  have hd := dense_of_line_polynomial f w hw hl
  have hx : x ∈ closure {v | f v ≠ 0} := hd x
  obtain ⟨v,hv,hvs⟩ := (mem_closure_iff_nhds.mp hx) S hS
  exact ⟨v,hvs,hv⟩

end RectangularH3.ElevenCore
