/- The Liouville fundamental-theorem argument of pinned Mathlib
   Mathlib.Analysis.Complex.Polynomial.Basic, from its constituent lemmas only.
   No global instance: the consumer passes this proof explicitly. -/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial

namespace RectangularH3.Backwards107
open Polynomial Bornology

private theorem complex_polynomial_root_0925 (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z : ℂ, p.IsRoot z := by
  by_contra! hroot
  have hdecay : Filter.Tendsto (fun z : ℂ => (p.eval z)⁻¹) (Filter.cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact Filter.tendsto_inv₀_cobounded.comp (by
      simpa only [tendsto_norm_atTop_iff_cobounded] using
        p.tendsto_norm_atTop hp tendsto_norm_cobounded_atTop)
  have hinv (z : ℂ) : (p.eval z)⁻¹ = 0 :=
    (p.differentiable.inv hroot).apply_eq_of_tendsto_cocompact z hdecay
  have hp0 : p = 0 := by
    apply Polynomial.funext
    intro z
    exact inv_injective (by simpa only [eval_zero, inv_zero] using hinv z)
  simp [hp0] at hp

theorem case3a_complex_alg_closed_0925 : IsAlgClosed ℂ :=
  IsAlgClosed.of_exists_root _ fun p _ hp =>
    complex_polynomial_root_0925 p (degree_pos_of_irreducible hp)

#print axioms case3a_complex_alg_closed_0925
end RectangularH3.Backwards107
