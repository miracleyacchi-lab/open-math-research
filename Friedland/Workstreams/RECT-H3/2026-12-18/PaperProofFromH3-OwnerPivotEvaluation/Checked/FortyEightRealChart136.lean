import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-! Transfer a cleared polynomial identity from a nonempty real open.
This lemma does not extract a single rational witness chart. -/
namespace RectangularH3.FortyEight
open Set Topology MvPolynomial
variable {σ : Type*}

theorem polynomial_zero_of_real_open136 (p : MvPolynomial σ ℝ)
    (U : Set (σ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ z ∈ U, eval z p = 0) : p = 0 := by
  obtain ⟨z,hz⟩ := hne
  have hn := hU.mem_nhds hz
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨J,_,D,hD,huD⟩ := hn
  apply MvPolynomial.funext_set D (fun i => infinite_of_mem_nhds (z i) (hD i))
  intro y hy
  rw [map_zero]
  exact h y (huD (fun i _ => hy i (Set.mem_univ _)))

theorem rational_chart_identities_complex136 {I : Type*}
    (p : I → MvPolynomial σ ℝ) (U : Set (σ → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ i z, z ∈ U → eval z (p i) = 0)
    (i : I) (z : σ → ℂ) : eval z ((p i).map Complex.ofRealHom) = 0 := by
  rw [polynomial_zero_of_real_open136 (p i) U hU hne (h i), map_zero, map_zero]

#print axioms rational_chart_identities_complex136
end RectangularH3.FortyEight
