import ContactOpen
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

namespace RectangularH3.LowDeficit
open MvPolynomial RectangularH3.Contact

/-- Every actual edge uses its original polynomial block difference D g.
An individual simple-spectrum specialization per edge (not a change of
the final difference) yields one joint simple-spectrum open. -/
theorem higher_actual_edge_common_open
    {G I σ : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (D : G → Matrix I I (MvPolynomial σ ℂ))
    (witness : ∀ g, ∃ z : σ → ℂ, ((D g).map (eval z)).charpoly.Separable) :
    Generic (fun z : σ → ℂ => ∀ g, ((D g).map (eval z)).charpoly.Separable) := by
  apply generic_forall
  intro g
  let P := (D g).charpoly
  let d := Fintype.card I
  let R := Polynomial.resultant P P.derivative d (d-1)
  have he (z : σ → ℂ) : eval z R =
      Polynomial.resultant ((D g).map (eval z)).charpoly
        ((D g).map (eval z)).charpoly.derivative := by
    let Q := ((D g).map (eval z)).charpoly
    have hQ : P.map (eval z) = Q := by
      exact (Matrix.charpoly_map (D g) (eval z)).symm
    have hD : Q.natDegree = d := Matrix.charpoly_natDegree_eq_dim _
    rw [← Polynomial.resultant_map_map P P.derivative d (d-1),
      ← Polynomial.derivative_map, hQ]
    exact congrArg₂ (fun m n => Polynomial.resultant Q Q.derivative m n)
      hD.symm (by rw [Polynomial.natDegree_derivative,hD])
  obtain ⟨z,hz⟩ := witness g
  have hn : R ≠ 0 := by
    intro hr
    have h := Polynomial.resultant_ne_zero _ _ ((Polynomial.separable_def _).mp hz)
    exact h (by rw [←he,hr,map_zero])
  refine ⟨R,hn,fun z hz' => ?_⟩
  rw [he] at hz'
  apply (Polynomial.separable_def _).mpr
  by_contra hn'
  exact hz' (Polynomial.resultant_eq_zero_iff.mpr
    ⟨Or.inl (Matrix.charpoly_monic _).ne_zero,hn'⟩)

#print axioms higher_actual_edge_common_open
end RectangularH3.LowDeficit
